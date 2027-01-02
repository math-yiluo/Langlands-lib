import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntryCharacter
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviSplit

/-! # Characters of the full diagonal Levi and their normalized exponents -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Shimura Langlands.LocalFactor.Archimedean
  SmoothModel SmoothModel.Component Module
open private SplitBlock.diag_real from Langlands.Endoscopy.GenericIntertwining.ArchimedeanBlockHeight

universe b

variable {n : ℕ}

namespace FlagPair

variable {K : Type} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  (P : FlagPair R completeLabel) (hu : R.toUnits = MonoidHom.id _)
  (hd : R.dagger = AlgebraInvolution.ofStar)

/-- The full diagonal action, including the positive real coordinates. -/
def HasDiagonalCharacters (π : HilbertRepresentation.{0,b} P.pair.leviSubgroup)
    (χ : Fin n → Kˣ →ₜ* ℂˣ) : Prop :=
  ∀ (g : P.pair.leviSubgroup) (x : Fin n → Kˣ), g.val.val = Matrix.diagonal (fun k => (x k : K)) →
    ∀ u, π.action g u = (∏ k, (χ k (x k) : ℂ)) • u

private def diagonalValues : (Fin n → Kˣ) →* Matrix (Fin n) (Fin n) K where
  toFun x := Matrix.diagonal (fun i => (x i : K))
  map_one' := by simp
  map_mul' x y := by rw [Matrix.diagonal_mul_diagonal]; rfl

/-- The full diagonal torus in the Levi. -/
def diagonalEntries : (Fin n → Kˣ) →ₜ* P.pair.leviSubgroup where
  toFun x := ⟨diagonalValues.toHomUnits x,by
    rw [P.complete_levi,hu,MonoidHom.id_apply]
    exact Matrix.isDiag_diagonal _⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x y)
  continuous_toFun := by
    have h : Continuous (diagonalValues (n := n) (K := K)) :=
      Continuous.matrix_diagonal (continuous_pi fun i => Units.continuous_val.comp (continuous_apply i))
    exact (Units.continuous_iff.mpr ⟨h,h.comp continuous_inv⟩ :
      Continuous (diagonalValues (n := n) (K := K)).toHomUnits).subtype_mk _

variable {π : HilbertRepresentation.{0,b} P.pair.leviSubgroup}
  (hi : π.IsIrreducible) (hv : π.IsUnitary)

/-- Continuous quasicharacter of the entire `i`th field factor. -/
def diagonalCharacter (i : Fin n) : Kˣ →ₜ* ℂˣ :=
  let hi' := (P.phaseParameter_spec hi hv).1.irreducible hi
  let hv' : (onZero π).IsUnitary := fun m => hv ⟨m,m.property.1⟩
  let c := (P.flagCharacter completeLabel_strictMono.injective hi' hv').comp (P.diagonalEntries hu)
  let χ : Kˣ →ₜ* ℂ := c.comp ⟨MonoidHom.mulSingle (fun _ : Fin n => Kˣ) i,
    continuous_mulSingle (A := fun _ : Fin n => Kˣ) i⟩
  ⟨χ.toMonoidHom.toHomUnits,Units.isEmbedding_val₀.continuous_iff.mpr χ.continuous⟩

theorem hasDiagonalCharacters : P.HasDiagonalCharacters π (P.diagonalCharacter hu hi hv) := by
  intro g x hx u
  have hi' := (P.phaseParameter_spec hi hv).1.irreducible hi
  have hv' : (onZero π).IsUnitary := fun m => hv ⟨m,m.property.1⟩
  let f := P.flagCharacter completeLabel_strictMono.injective hi' hv'
  have hg : P.diagonalEntries hu x = g := Subtype.ext (Units.ext hx.symm)
  rw [P.flagCharacter_action completeLabel_strictMono.injective hi' hv']
  congr 1
  change f g = ∏ i, (f.comp (P.diagonalEntries hu)) (Pi.mulSingle i (x i))
  rw [← map_prod,Finset.univ_prod_mulSingle]
  change f g = f (P.diagonalEntries hu x)
  rw [hg]

include hu hd in
theorem split_entries (X : P.pair.splitPart) :
    (P.pair.splitPartExp X).val.val = Matrix.diagonal fun i =>
      (splitScale K (RCLike.re (X.val i i)) : K) := by
  have hx : X.val = Matrix.diagonal fun i => algebraMap ℝ K (RCLike.re (X.val i i)) := by
    simp only [SplitBlock.diag_real (P := P) hd]
    exact (P.scalar_of_injective completeLabel_strictMono.injective _ X.property).1.diagonal_diag.symm
  have he := toUnits_splitPartExp_diagonal P X _ hx
  rw [hu,MonoidHom.id_apply] at he
  simp only [RCLike.algebraMap_eq_ofReal] at he
  exact he

private theorem radial_scale {χ : Kˣ →ₜ* ℂˣ} {z : ℂ} (h : SplitRadial χ (finrank ℝ K) z) (x : ℝ) :
    (χ (splitScale K x) : ℂ) = Complex.exp (z * ((finrank ℝ K : ℝ) * x : ℝ)) := by
  have hn : ‖(splitScale K x : K)‖ = Real.exp x := by
    change ‖(Real.exp x : K)‖ = _
    rw [RCLike.norm_ofReal,abs_of_pos (Real.exp_pos x)]
  have hp : splitPhase (splitScale K x) = 1 := by
    rw [splitPhase,hn,Real.log_exp,div_self']
  rw [h,hp,map_one,Units.val_one,one_mul,hn,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'),
    ← Complex.ofReal_log (Real.exp_pos x).le,Real.log_exp,Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 1
  ring

variable {P} {χ : Fin n → Kˣ →ₜ* ℂˣ} {u : Fin n → ℂ}

include hu hd in
theorem HasDiagonalCharacters.split (h : P.HasDiagonalCharacters π χ)
    (hr : ∀ i, SplitRadial (χ i) (finrank ℝ K) (u i)) : SplitAction π (P.entryParameter u) := by
  intro X v
  rw [h _ _ (P.split_entries hu hd X),entryParameter_apply,Complex.exp_sum]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Matrix.smul_apply,RCLike.smul_re]
  exact radial_scale (hr i) _

include hu hd in
theorem HasDiagonalCharacters.exponents (h : P.HasDiagonalCharacters π χ)
    (hr : ∀ i, SplitRadial (χ i) (finrank ℝ K) (u i)) :
    P.entryCoordinates hu hd (P.phaseParameter hi hv) = u := by
  rw [← P.phaseParameter_unique hi hv (h.split hu hd hr),P.entryCoordinates_entryParameter]

end FlagPair

section Real

variable {π : HilbertRepresentation.{0,b} (glRealComplete n).pair.leviSubgroup}
  (hi : π.IsIrreducible) (hu : π.IsUnitary)

theorem glReal_diagonalCharacters :
    (glRealComplete n).HasDiagonalCharacters π
      (fun i => (realCharacterData ((glRealComplete n).diagonalCharacter rfl hi hu i)).character) :=
  (glRealComplete n).hasDiagonalCharacters rfl hi hu

theorem glReal_diagonalExponents {δ : Fin n → RealCharacterData}
    (h : (glRealComplete n).HasDiagonalCharacters π (fun i => (δ i).character)) :
    (glRealComplete n).entryCoordinates rfl rfl ((glRealComplete n).phaseParameter hi hu) =
      fun i => (δ i).exponent := by
  apply h.exponents rfl rfl hi hu
  intro i
  rw [finrank_self]
  exact SplitRadial.real (δ i)

end Real

section Complex

variable {π : HilbertRepresentation.{0,b} (glComplexComplete n).pair.leviSubgroup}
  (hi : π.IsIrreducible) (hu : π.IsUnitary)

theorem glComplex_diagonalCharacters :
    (glComplexComplete n).HasDiagonalCharacters π
      (fun i => (complexCharacterData ((glComplexComplete n).diagonalCharacter rfl hi hu i)).character) :=
  (glComplexComplete n).hasDiagonalCharacters rfl hi hu

theorem glComplex_diagonalExponents {δ : Fin n → ComplexCharacterData}
    (h : (glComplexComplete n).HasDiagonalCharacters π (fun i => (δ i).character)) :
    (glComplexComplete n).entryCoordinates rfl rfl ((glComplexComplete n).phaseParameter hi hu) =
      fun i => (δ i).exponent := by
  apply h.exponents rfl rfl hi hu
  intro i
  rw [Complex.finrank_real_complex]
  exact SplitRadial.complex (δ i)

end Complex

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
