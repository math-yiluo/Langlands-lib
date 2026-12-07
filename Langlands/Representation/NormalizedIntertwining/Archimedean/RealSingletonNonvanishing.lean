import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactPictureNonvanishing
import Langlands.Representation.NormalizedIntertwining.Archimedean.InversionBruhatUniqueness
import Langlands.Representation.NormalizedIntertwining.Archimedean.ExchangeIdentity
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonCompactPicture
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonStrictCone
import Langlands.Representation.Archimedean.OrthogonalFinitePolynomial

/-! # Nonvanishing of the real singleton intertwining integrals -/

noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open PrincipalSeriesExtension GramFormula RealGramFunction RealCompactPicture

set_option backward.isDefEq.respectTransparency false

namespace RealCompactPicture

variable {N : ℕ}

/-- The inverse of an invertible upper triangular matrix is upper triangular. -/
theorem isUpperTriangular_inv {g : Langlands.GeneralLinear N ℝ}
    (h : (g : Matrix (Fin N) (Fin N) ℝ).IsUpperTriangular) :
    ((g⁻¹ : Langlands.GeneralLinear N ℝ) : Matrix (Fin N) (Fin N) ℝ).IsUpperTriangular := by
  have := g.invertible
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular h

/-- The point `diag(ε_b) κ̂(w⁻¹ n(x))` of `O(N)` attached to a sign pattern `b` and inversion
coordinates `x`. -/
def compactPoint (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
    (y : (Fin N → Bool) × (InversionCoordinates B σ → ℝ)) : Matrix.unitaryGroup (Fin N) ℝ :=
  signDiagonal (fun i => boolSign (y.1 i)) *
    signedOrthogonalPart ((weylRepresentative ℝ B σ)⁻¹ * inversionRadical ℝ B σ y.2)

theorem continuous_compactPoint (B : BlockShape N) (σ : Equiv.Perm (Fin B.length)) :
    Continuous (compactPoint B σ) :=
  ((continuous_of_discreteTopology (f := fun b : Fin N → Bool =>
      signDiagonal (fun i => boolSign (b i)))).comp continuous_fst).mul
    (RealCartanCompactSupport.continuous_signedOrthogonalPart.comp
      ((continuous_const.mul (continuous_inversionRadical _ σ)).comp continuous_snd))

/-- The compact-picture point determines the sign pattern and the inversion coordinates. -/
theorem compactPoint_injective (B : BlockShape N) (σ : Equiv.Perm (Fin B.length)) :
    Function.Injective (compactPoint B σ) := by
  rintro ⟨b, x⟩ ⟨b', x'⟩ h
  simp only [compactPoint] at h
  have hDup (ε : Fin N → ℝ) : (((Unitary.toUnits (signDiagonal ε) :
      Langlands.GeneralLinear N ℝ)) : Matrix (Fin N) (Fin N) ℝ).IsUpperTriangular :=
    Matrix.blockTriangular_diagonal _
  have hx : x = x' := by
    apply eq_of_isUpperTriangular_weyl_inversionRadical B σ
    generalize (weylRepresentative ℝ B σ)⁻¹ * inversionRadical ℝ B σ x = g at h ⊢
    generalize (weylRepresentative ℝ B σ)⁻¹ * inversionRadical ℝ B σ x' = g' at h ⊢
    have hkk : Unitary.toUnits (signedOrthogonalPart g) *
        (Unitary.toUnits (signedOrthogonalPart g'))⁻¹ =
          (Unitary.toUnits (signDiagonal fun i => boolSign (b i)))⁻¹ *
            Unitary.toUnits (signDiagonal fun i => boolSign (b' i)) := by
      rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq, ← map_mul, ← map_mul, h]
    have hsplit : g * g'⁻¹ = (g * (Unitary.toUnits (signedOrthogonalPart g))⁻¹) *
        (Unitary.toUnits (signedOrthogonalPart g) *
          (Unitary.toUnits (signedOrthogonalPart g'))⁻¹) *
        (g' * (Unitary.toUnits (signedOrthogonalPart g'))⁻¹)⁻¹ := by
      group
    rw [hsplit, hkk]
    have h3 : (((Unitary.toUnits (signDiagonal fun i => boolSign (b i)))⁻¹ *
        Unitary.toUnits (signDiagonal fun i => boolSign (b' i)) :
          Langlands.GeneralLinear N ℝ) : Matrix (Fin N) (Fin N) ℝ).IsUpperTriangular := by
      rw [Units.val_mul]
      exact (isUpperTriangular_inv (hDup _)).mul (hDup _)
    have := ((isUpperTriangular_mul_inv_signedOrthogonalPart g).mul h3).mul
      (isUpperTriangular_inv (isUpperTriangular_mul_inv_signedOrthogonalPart g'))
    rwa [← Units.val_mul, ← Units.val_mul] at this
  subst hx
  have hε := mul_right_cancel h
  refine Prod.ext (funext fun i => boolSign_injective ?_) rfl
  have := congrFun (congrFun (congrArg Subtype.val hε) i) i
  simpa [signDiagonal, Matrix.diagonal_apply_eq, signReal_boolSign] using this

end RealCompactPicture

variable {n : ℕ}

private theorem realTwisted_apply (d : Fin n → RealCharacterData)
    (s : Fin n → ℂ) (k : Fin n) (a : ℝˣ) :
    singletonTwistedCharacter (realSingletonChar d) s k.val a =
      (((a : ℝ) / |(a : ℝ)| : ℝ) : ℂ) ^ (d k).parity.val *
        ((|(a : ℝ)| : ℝ) : ℂ) ^ ((d k).exponent + s k) := by
  have hd : Matrix.GeneralLinearGroup.det (GeneralLinear.scalar a : Langlands.GeneralLinear 1 ℝ) = a := by
    simp [GeneralLinear.scalar, Matrix.GeneralLinearGroup.det_scalar]
  simp only [singletonTwistedCharacter, dite_eq_left k.isLt, singletonCoordinateWeight,
    Pi.zero_apply, add_zero, normalizedAbsUnits_apply, Module.finrank_self, pow_one, Real.norm_eq_abs,
    realSingletonChar, MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom, hd]
  change _ * ((d k).character a : ℂ) = _
  rw [(d k).character_eq,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr a.ne_zero))]
  ring

private theorem realTwisted_signUnit (d : Fin n → RealCharacterData)
    (s : Fin n → ℂ) (k : Fin n) (a : ℝˣ) :
    singletonTwistedCharacter (realSingletonChar d) s k.val (signUnit a) =
      ((signReal (a : ℝ) : ℝ) : ℂ) ^ (d k).parity.val := by
  rw [realTwisted_apply, abs_signUnit, Complex.ofReal_one, Complex.one_cpow,
    mul_one, div_one, signUnit_val]

private theorem realTwisted_signUnit_mul (d : Fin n → RealCharacterData)
    (s : Fin n → ℂ) (k : ℕ) (a : ℝˣ) :
    singletonTwistedCharacter (realSingletonChar d) s k a =
      singletonTwistedCharacter (realSingletonChar d) s k (signUnit a) *
        ((|(a : ℝ)| : ℝ) : ℂ) ^ (if h : k < n then (d ⟨k, h⟩).exponent + s ⟨k, h⟩ else 0) := by
  by_cases hk : k < n
  · let l : Fin n := ⟨k, hk⟩
    rw [dite_eq_left hk]
    change singletonTwistedCharacter (realSingletonChar d) s l.val a =
      singletonTwistedCharacter (realSingletonChar d) s l.val (signUnit a) * _
    rw [realTwisted_apply, realTwisted_signUnit,
      RealStandardNontrivial.div_abs_eq_signReal]
  · simp [singletonTwistedCharacter, hk]

/-- **Nonvanishing of the real singleton intertwining integrals.** For singleton blocks of real
characters, an intertwining map given by a convergent defining integral is nonzero. -/
theorem real_singleton_intertwiningIntegral_ne_zero
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hχ : ∀ k (v : (π k).KFinite) g, v.val g = (realSingletonChar d k g : ℂ) * v.val 1)
    (hχmem : ∀ k, (fun g => (realSingletonChar d k g : ℂ)) ∈ (π k).space)
    {μ : AdditiveHaarMeasure ℝ} {σ : Equiv.Perm (Fin (singletons n).length)} {s : Fin n → ℂ}
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hA : IsIntertwiningIntegral μ σ π s A) : A ≠ 0 := by
  classical
  let e (k : ℕ) := if h : k < n then (d ⟨k, h⟩).exponent + s ⟨k, h⟩ else 0
  let s' := shiftedExponent n e
  let p : Fin n → ℕ := fun l => (d l).parity.val
  have hp : ∀ l, p l ≤ 1 := fun l => Nat.lt_succ_iff.mp (d l).parity.isLt
  have hpar : ∀ (l : Fin n) (x : ℝˣ),
      singletonTwistedCharacter (realSingletonChar d) s l (signUnit x) =
        ((signReal x : ℝ) : ℂ) ^ p l := fun l x => realTwisted_signUnit d s l x
  have hmem : ∀ P, HasSignParity (singletonTwistedCharacter (realSingletonChar d) s) P →
      gramFunction s' P ∈ inducedKFinite π s := by
    intro P hP
    rw [inducedKFinite_singletons_eq_principalSeries (realSingletonChar d) hχ hχmem]
    exact gramFunction_mem_kFiniteFunctions e (realTwisted_signUnit_mul d s) hP
  let ν : Measure (InversionCoordinates (singletons n) σ → ℝ) := Measure.pi fun _ => μ.measure
  let G : (InversionCoordinates (singletons n) σ → ℝ) → Langlands.GeneralLinear n ℝ :=
    fun x => (weylRepresentative ℝ (singletons n) σ)⁻¹ * inversionRadical ℝ (singletons n) σ x
  have hG : Continuous G := continuous_const.mul (continuous_inversionRadical _ σ)
  have hfactor : ∀ P g, gramFunction s' P g =
      gramFunction s' 1 g * orthogonalEval P (signedOrthogonalPart g) := by
    intro P g
    rw [gramFunction_eq_extension s' P]
    rfl
  -- The common factor `W` of the compact picture.
  let W : (InversionCoordinates (singletons n) σ → ℝ) → ℂ := fun x => gramFunction s' 1 (G x)
  have hWcont : Continuous W := (contMDiff_gramFunction s' 1).continuous.comp hG
  have hWint : Integrable W ν := by
    have hrow : ∀ c : Fin n → Fin n,
        Integrable (fun x => gramFunction s' (rowPolynomial p c) (G x)) ν := by
      intro c
      simpa only [mul_one] using (hA ⟨_, hmem _ (hasSignParity_rowPolynomial p hpar c)⟩ 1).1
    refine (integrable_finsetSum Finset.univ fun c _ => (hrow c).norm).mono'
      hWcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    calc ‖W x‖ = ‖W x‖ * 1 := (mul_one _).symm
      _ ≤ ‖W x‖ * ∑ c : Fin n → Fin n,
          ‖orthogonalEval (rowPolynomial p c) (signedOrthogonalPart (G x))‖ :=
        mul_le_mul_of_nonneg_left (one_le_sum_norm_orthogonalEval_rowPolynomial p hp _)
          (norm_nonneg _)
      _ = ∑ c : Fin n → Fin n, ‖gramFunction s' (rowPolynomial p c) (G x)‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hfactor (rowPolynomial p c) (G x), norm_mul]
  have hW0 : ∀ g : Langlands.GeneralLinear n ℝ, gramFunction s' 1 g ≠ 0 := by
    intro g
    have hup := isUpperTriangular_mul_inv_signedOrthogonalPart g
    obtain ⟨β, hβ⟩ : ∃ β, β = g * (Unitary.toUnits (signedOrthogonalPart g))⁻¹ := ⟨_, rfl⟩
    rw [← hβ] at hup
    have hdiag : ∀ l, (β : Matrix (Fin n) (Fin n) ℝ) l l ≠ 0 :=
      (hup.det_ne_zero_iff).mp (Matrix.GeneralLinearGroup.det_ne_zero β)
    have hgβ : (g : Matrix (Fin n) (Fin n) ℝ) = (β : Matrix (Fin n) (Fin n) ℝ) *
        ((signedOrthogonalPart g : Matrix.unitaryGroup (Fin n) ℝ) :
          Matrix (Fin n) (Fin n) ℝ) := by
      have h' : g = β * Unitary.toUnits (signedOrthogonalPart g) := by
        rw [hβ, inv_mul_cancel_right]
      have h'' := congrArg Units.val h'
      rw [Units.val_mul] at h''
      exact h''
    rw [gramFunction_eq_extension, extension_eq s' _ hup hdiag (signedOrthogonalPart g).2 hgβ]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ => ?_) ?_
    · intro h0
      exact Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (hdiag l))
        ((Complex.cpow_eq_zero_iff _ _).mp h0).1
    · simp [orthogonalEval]
  intro hzero
  have hint0 : ∀ P, ∫ x, gramFunction s' (signProjection p P) (G x) ∂ν = 0 := by
    intro P
    have h := (hA ⟨_, hmem _ (hasSignParity_signProjection p hpar P)⟩ 1).2
    rw [hzero] at h
    simpa using h
  -- The measure detecting the compact picture.
  let ρ : Measure ((Fin n → Bool) × (InversionCoordinates (singletons n) σ → ℝ)) :=
    (Measure.count : Measure (Fin n → Bool)).prod ν
  let H : (Fin n → Bool) × (InversionCoordinates (singletons n) σ → ℝ) → ℂ :=
    fun y => signCharacter p y.1 * W y.2
  let c : Fin n × Fin n → C(Matrix.unitaryGroup (Fin n) ℝ, ℝ) := fun ij =>
    ⟨fun k => (k : Matrix (Fin n) (Fin n) ℝ) ij.1 ij.2,
      continuous_subtype_val.matrix_elem ij.1 ij.2⟩
  have hsc : ∀ b, signCharacter p b ≠ 0 := fun b =>
    left_ne_zero_of_mul_eq_one (signCharacter_mul_self p b)
  have hHint : Integrable H ρ := (Integrable.of_finite).mul_prod hWint
  have hH0 : ∀ᵐ y ∂ρ, H y ≠ 0 :=
    Filter.Eventually.of_forall fun y => mul_ne_zero (hsc y.1) (hW0 _)
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin n → ℝ))
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix.unitaryGroup (Fin n) ℝ) :=
    Topology.IsInducing.subtypeVal.pseudoMetrizableSpace
  have hpoly : ∀ P : MvPolynomial (Fin n × Fin n) ℂ,
      ∫ y, H y * MvPolynomial.eval (fun ij => (c ij (compactPoint (singletons n) σ y) : ℂ)) P
        ∂ρ = 0 := by
    intro P
    let φ : C(Matrix.unitaryGroup (Fin n) ℝ, ℂ) :=
      ⟨orthogonalEval P, (MvPolynomial.continuous_eval P).comp
        (continuous_pi fun ij => Complex.continuous_ofReal.comp
          (continuous_subtype_val.matrix_elem ij.1 ij.2))⟩
    have hφint : ∀ b, Integrable (fun x =>
        H (b, x) * φ (compactPoint (singletons n) σ (b, x))) ν := fun b =>
      (hWint.const_mul (signCharacter p b)).mul_bdd
        (φ.continuous.comp ((continuous_compactPoint _ σ).comp
          (Continuous.prodMk_right b))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => φ.norm_coe_le_norm _)
    have hFint : Integrable (fun y => H y * φ (compactPoint (singletons n) σ y)) ρ :=
      hHint.mul_bdd (φ.continuous.comp (continuous_compactPoint _ σ)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => φ.norm_coe_le_norm _)
    change ∫ y, H y * φ (compactPoint (singletons n) σ y) ∂ρ = 0
    rw [integral_prod _ hFint, integral_fintype Integrable.of_finite]
    simp only [count_real_singleton, one_smul]
    rw [← integral_finsetSum _ fun b _ => hφint b, ← hint0 P]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ∑ b, signCharacter p b * W x * orthogonalEval P
        (signDiagonal (fun i => boolSign (b i)) * signedOrthogonalPart (G x)) =
      gramFunction s' (signProjection p P) (G x)
    rw [hfactor (signProjection p P) (G x), orthogonalEval_signProjection, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hρ := measure_eq_zero_of_integral_mul_polynomial_eq_zero hHint hH0
    (continuous_compactPoint _ σ) (compactPoint_injective _ σ) c
    (fun k k' h => Subtype.ext (Matrix.ext fun i j => h (i, j))) hpoly
  have hν : ν Set.univ ≠ 0 := IsOpen.measure_ne_zero ν isOpen_univ Set.univ_nonempty
  have hprod : ρ ({fun _ => false} ×ˢ Set.univ) = ν Set.univ := by
    simp only [ρ, Measure.prod_prod, Measure.count_singleton, one_mul]
  rw [hρ] at hprod
  exact hν (hprod.symm.trans rfl)

/-- On the strict inversion cone `Re(s_i - s_j + e_i - e_j) > 0`, the real singleton intertwining
operator has an unnormalized presentation that is regular with nonzero value. -/
theorem exists_real_singleton_presentation_regular_ne_zero (μ : AdditiveHaarMeasure ℝ)
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hadm : ∀ a, IsAdmissibleGKModule (π a).gkRep)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (realSingletonChar d a x : ℂ)) ∈ (π a).space)
    (σ : Equiv.Perm (Fin (singletons n).length)) :
    ∃ P, IsUnnormalizedPresentation μ σ π P ∧
      ∀ s : Fin n → ℂ, (∀ ij ∈ permutationInversions n σ,
        0 < (s ij.1 - s ij.2 + (d ij.1).exponent - (d ij.2).exponent).re) →
          P.IsRegularAt s ∧ P.value s ≠ 0 := by
  obtain ⟨P, hP⟩ := exists_real_singleton_strictConePresentation μ d hadm hχ hχmem σ
  refine ⟨P, hP.isUnnormalizedPresentation, fun s hs => ?_⟩
  obtain ⟨hreg, hint⟩ := hP s hs
  exact ⟨hreg, real_singleton_intertwiningIntegral_ne_zero d hχ hχmem hint⟩

end Langlands.NormalizedIntertwining.Archimedean
