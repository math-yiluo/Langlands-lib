import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDiagonalAction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDiagonalFactors
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryValue

/-! # Inversion products for full diagonal inducing characters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura Langlands.GeneralLinear Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors
  SmoothModel SmoothModel.Component SmoothModel.PhaseCoordinate SmoothModel.RootSpectrum MatrixFrame

universe b

variable {n : ℕ} {K : Type} [RCLike K]

/-- The continuous projection of a field unit onto its phase. -/
def entryPhase : Kˣ →ₜ* Kˣ where
  toFun := splitPhase
  map_one' := splitPhase_of_norm_one _ (by simp)
  map_mul' := splitPhase_mul
  continuous_toFun := continuous_splitPhase

theorem FlagPair.HasDiagonalCharacters.compact [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
    {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
    {P : FlagPair R completeLabel} {π : HilbertRepresentation.{0,b} P.pair.leviSubgroup}
    {χ : Fin n → Kˣ →ₜ* ℂˣ} (h : P.HasDiagonalCharacters π χ)
    (hu : R.toUnits = MonoidHom.id _) (hd : R.dagger = AlgebraInvolution.ofStar) :
    P.HasEntryCharacters (onZero π) (fun i => (χ i).comp entryPhase) := by
  intro g x hx ℓ u
  have hn := ((P.mem_zeroLevi_iff_norm completeLabel_strictMono.injective hd g).mp g.property).2
  rw [hu,MonoidHom.id_apply,hx] at hn
  have he (i) : entryPhase (x i) = x i := by
    apply splitPhase_of_norm_one
    simpa only [Matrix.diagonal_apply_eq] using hn i
  have e : (onZero π).action g u = (∏ i, (χ i (x i) : ℂ)) • u :=
    h ⟨g,g.property.1⟩ x hx u
  rw [e,map_smul,smul_eq_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change (χ i (x i) : ℂ) = (χ i (entryPhase (x i)) : ℂ)
  rw [he]

/-- Keep the given parity and discard the radial part. -/
def realAngularPart (d : RealCharacterData) : RealCharacterData where
  character := d.character.comp entryPhase
  parity := d.parity
  exponent := 0
  character_eq x := by
    have h : |(splitPhase x : ℝ)| = 1 := splitPhase_norm x
    change (d.character (splitPhase x) : ℂ) = _
    rw [d.character_eq,h,div_one,Complex.ofReal_one,Complex.one_cpow,Complex.cpow_zero,splitPhase_val]
    rfl

/-- Keep the given circle weight and discard the radial part. -/
def complexAngularPart (d : ComplexCharacterData) : ComplexCharacterData where
  character := d.character.comp entryPhase
  weight := d.weight
  exponent := 0
  character_eq x := by
    change (d.character (splitPhase x) : ℂ) = _
    rw [d.character_eq,splitPhase_norm,Complex.ofReal_one,div_one,Complex.one_cpow,mul_zero,
      Complex.cpow_zero,splitPhase_val]
    rfl

private local instance (n : ℕ) (K : Type) [RCLike K] : MeasurableSpace (GeneralLinear n K) := borel _
private local instance (n : ℕ) (K : Type) [RCLike K] : BorelSpace (GeneralLinear n K) := ⟨rfl⟩

section Real

variable (a : ℝˣ) (p : Equiv.Perm (Fin n))
  {π : HilbertRepresentation.{0,b} (glRealComplete n).pair.leviSubgroup}
  (hi : π.IsIrreducible) (hu : π.IsUnitary) {δ : Fin n → RealCharacterData}
  (h : (glRealComplete n).HasDiagonalCharacters π (fun i => (δ i).character))

/-- The variable is the extra twist relative to the full inducing representation. -/
def realDiagonalProduct (δ : Fin n → RealCharacterData) (u : Fin n → ℂ) : ℂ :=
  ∏ ij ∈ permutationInversions n p,
    realModifiedGamma a (groundScale a) (groundScale_pos a)
      ((δ ij.1).mul (δ ij.2).inverse) (u ij.1 - u ij.2)

include h in
theorem glReal_diagonalProduct (z : (glRealComplete n).pair.ComplexDual) :
    let P := glRealComplete n
    realDiagonalProduct a p δ (P.entryCoordinates rfl rfl (z - P.phaseParameter hi hu)) =
      realEntryProduct a (fun i => realAngularPart (δ i)) (fun _ => rfl) p
        (P.entryCoordinates rfl rfl z) := by
  let P := glRealComplete n
  have he (i) : P.entryCoordinates rfl rfl (z - P.phaseParameter hi hu) i =
      P.entryCoordinates rfl rfl z i - (δ i).exponent := by
    exact congrArg (fun x => P.entryCoordinates rfl rfl z i - x)
      (congrFun (glReal_diagonalExponents hi hu h) i)
  refine Finset.prod_congr rfl ?_
  intro ij _
  rw [realQuotientBlock_shift a δ (fun i => realAngularPart (δ i)) (fun _ => rfl) (fun _ => rfl),
    he,he]
  congr 1
  ring

include h in
set_option maxHeartbeats 800000 in
theorem glReal_diagonalValue
    (he : (glRealComplete n).Returns rfl rfl π (glRealTitsLift (complete_based p))) :
    let P := glRealComplete n
    let T := glRealDirections n
    let t := P.phaseParameter hi hu
    ∃! A, P.UpperComparison rfl (realScaledCharacter a) a T p π t A ∧
      T.EntryValue p (glRealFrame completeLabel) (groundScale a)
        (fun z => realDiagonalProduct a p δ (P.entryCoordinates rfl rfl (z - t))) π t A := by
  have hf := funext (glReal_diagonalProduct a p hi hu h)
  dsimp only at hf ⊢
  rw [hf]
  exact glReal_entryValue a p hi hu he (δ := fun i => realAngularPart (δ i)) (fun _ => rfl)
    (h.compact rfl rfl)

end Real

section Complex

variable (a : ℝˣ) (p : Equiv.Perm (Fin n))
  {π : HilbertRepresentation.{0,b} (glComplexComplete n).pair.leviSubgroup}
  (hi : π.IsIrreducible) (hu : π.IsUnitary) {δ : Fin n → ComplexCharacterData}
  (h : (glComplexComplete n).HasDiagonalCharacters π (fun i => (δ i).character))

/-- The variable is the extra twist relative to the full inducing representation. -/
def complexDiagonalProduct (δ : Fin n → ComplexCharacterData) (u : Fin n → ℂ) : ℂ :=
  ∏ ij ∈ permutationInversions n p,
    complexModifiedGamma (realToComplex a) (groundScale a ^ 2) (pow_pos (groundScale_pos a) _)
      ((δ ij.1).mul (δ ij.2).inverse) (u ij.1 - u ij.2)

include h in
theorem glComplex_diagonalProduct (z : (glComplexComplete n).pair.ComplexDual) :
    let P := glComplexComplete n
    complexDiagonalProduct a p δ (P.entryCoordinates rfl rfl (z - P.phaseParameter hi hu)) =
      complexEntryProduct a (fun i => complexAngularPart (δ i)) (fun _ => rfl) p
        (P.entryCoordinates rfl rfl z) := by
  let P := glComplexComplete n
  have he (i) : P.entryCoordinates rfl rfl (z - P.phaseParameter hi hu) i =
      P.entryCoordinates rfl rfl z i - (δ i).exponent := by
    exact congrArg (fun x => P.entryCoordinates rfl rfl z i - x)
      (congrFun (glComplex_diagonalExponents hi hu h) i)
  refine Finset.prod_congr rfl ?_
  intro ij _
  rw [complexQuotientBlock_shift a δ (fun i => complexAngularPart (δ i)) (fun _ => rfl) (fun _ => rfl),
    he,he]
  congr 1
  ring

include h in
set_option maxHeartbeats 800000 in
theorem glComplex_diagonalValue
    (he : (glComplexComplete n).Returns rfl rfl π (glComplexTitsLift (complete_based p))) :
    let P := glComplexComplete n
    let T := glComplexDirections n
    let t := P.phaseParameter hi hu
    ∃! A, P.UpperComparison rfl (complexScaledCharacter (realToComplex a)) a T p π t A ∧
      T.EntryValue p (glComplexFrame completeLabel) (complexLebesgueScale (realToComplex a))
        (fun z => complexDiagonalProduct a p δ (P.entryCoordinates rfl rfl (z - t))) π t A := by
  have hf := funext (glComplex_diagonalProduct a p hi hu h)
  dsimp only at hf ⊢
  rw [hf]
  exact glComplex_entryValue a p hi hu he (δ := fun i => complexAngularPart (δ i)) (fun _ => rfl)
    (h.compact rfl rfl)

end Complex

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
