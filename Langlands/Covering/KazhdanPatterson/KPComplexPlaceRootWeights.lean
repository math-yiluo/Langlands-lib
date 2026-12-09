import Langlands.Covering.KazhdanPatterson.KPComplexPlaceFlatRestriction
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacterPowers
import Langlands.Global.Factors.HeckeArchimedeanComponents

/-! # Root-power characters at a split complex place -/

noncomputable section

set_option autoImplicit false

open NumberField Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.Global.HeckeFunctionalEquation Langlands.LocalFactor.Archimedean
open scoped Classical commutatorElement

namespace Langlands.KazhdanPatterson

universe u w

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  {v : NumberField.InfinitePlace K} (hv : v.IsComplex)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsComplex hv

/-- At a split complex place, the lift of the complex coroot has trivial commutator
with the coordinate sign, so the root-power element is its `n`th power. -/
theorem kpRootPowerElement_complexPlace (hA : ∀ a : A, a ^ n = 1)
    (s : Langlands.GeneralLinear r ℂ →* E)
    (hs : ∀ g, p (s g) = (Pᵥ).inclusion r g) (i j : Fin r) (x : ℂˣ) :
    kpRootPowerElement D c hA i j ((Pᵥ).unitIdele x) =
      kpComplexPlaceDiagonalLift D c hv s hs (kpCorootTuple i j x) ^ n := by
  let a := (s.comp Iwasawa.diagonalUnits).comp (kpCorootTuple i j)
  have hproj (z : ℂˣ) : p (a z) = kpCorootMatrix i j ((Pᵥ).unitIdele z) := by
    change p (s (Iwasawa.diagonalUnits (kpCorootTuple i j z))) = _
    rw [hs, show Iwasawa.diagonalUnits (kpCorootTuple i j z) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits ℂ (kpCorootTuple i j z) from Units.ext rfl,
      (Pᵥ).inclusion_diagonalMatrixUnits, kpCorootMatrix, MonoidHom.comp_apply]
    exact congrArg _ (kpCorootTuple_map ((Pᵥ).unitIdele.toMonoidHom) i j z)
  obtain ⟨b, hb⟩ := kpNumberFieldAdelicProjection_surjective D (kpSignMatrix K i)
  have hcomm (z : ℂˣ) : p ⁅a z, b⁆ = 1 := by
    rw [map_commutatorElement, hproj, hb]
    exact diagonalMatrixUnits_commutatorElement _ _ _
  obtain ⟨y, hy⟩ : ∃ y : ℂˣ, y ^ n = x := by
    let t := Complex.log (x : ℂ) / n
    refine ⟨Units.mk0 (Complex.exp t) (Complex.exp_ne_zero t), Units.ext ?_⟩
    change Complex.exp t ^ n = (x : ℂ)
    rw [← Complex.exp_nat_mul, show (n : ℂ) * t = Complex.log (x : ℂ) from
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n)), Complex.exp_log x.ne_zero]
  have hsign : ⁅a x, b⁆ = 1 := by
    have hdiv : a x = a y ^ n := by rw [← map_pow, hy]
    rw [hdiv, commutatorElement_pow_left_of_mem_center
      (kpNumberFieldAdelicProjection_ker_le_center D (MonoidHom.mem_ker.mpr (hcomm y)))]
    exact kpNumberFieldAdelicProjection_ker_pow D hA _ (hcomm y)
  apply Subtype.ext
  change kpRootPowerLift D (kpSignMatrix K i) (kpCorootMatrix i j ((Pᵥ).unitIdele x)) = a x ^ n
  rw [← hb, ← hproj x, kpRootPowerLift_eq D hA, hsign, one_pow, mul_one]

private theorem kpComplexCharacter_div_pow (k l : ℤ) (e f : ℂ) (z : ℂˣ) (m : ℕ) :
    (kpComplexCharacter k e z / kpComplexCharacter l f z) ^ m =
      kpComplexCharacter ((m : ℤ) * (k - l)) ((m : ℂ) * (e - f)) z := by
  have hnorm : (‖(z : ℂ)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)
  have hphase : (z : ℂ) / (‖(z : ℂ)‖ : ℂ) ≠ 0 := div_ne_zero z.ne_zero hnorm
  have habs : ((‖(z : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_pow]
    exact pow_ne_zero _ hnorm
  rw [kpComplexCharacter, kpComplexCharacter, kpComplexCharacter, zpow_mul',
    zpow_natCast, Complex.cpow_nat_mul, zpow_sub₀ hphase, Complex.cpow_sub _ _ habs,
    mul_div_mul_comm, mul_pow]

/-- The complex part of the root-power Hecke character has the difference of the
diagonal polar weights and exponents, multiplied by the covering degree. -/
def KPComplexPlaceRootWeightsStatement : Prop :=
  ∀ (_hA : ∀ a : A, a ^ n = 1) (s : Langlands.GeneralLinear r ℂ →* E)
    (hs : ∀ g, p (s g) = (Pᵥ).inclusion r g) (η : kpPowerCenterPreimage D c →* ℂˣ)
    (k : Fin r → ℤ) (e : Fin r → ℂ),
    (∀ a : Fin r → ℂˣ, (η (kpComplexPlaceDiagonalLift D c hv s hs a) : ℂ) =
      ∏ i, kpComplexCharacter (k i) (e i) (a i)) →
    ∀ (i j : Fin r) (χ : HeckeCharacter K), IsKPRootPowerHeckeCharacter D c η i j χ →
      ∃ d : ComplexCharacterData, IsComplexCharacterPresentation hv (χ.infiniteComponent v) d ∧
        d.weight = (n : ℤ) * (k i - k j) ∧ d.exponent = (n : ℂ) * (e i - e j)

theorem kpComplexPlaceRootWeights : KPComplexPlaceRootWeightsStatement D c hv := by
  intro hA s hs η k e hdiag i j χ hχ
  let θ := (Units.coeHom ℂ).comp (η.comp (kpComplexPlaceDiagonalLift D c hv s hs))
  have hsingle (l : Fin r) (z : ℂˣ) :
      θ (Pi.mulSingle l z) = kpComplexCharacter (k l) (e l) z := by
    change (η (kpComplexPlaceDiagonalLift D c hv s hs (Pi.mulSingle l z)) : ℂ) = _
    rw [hdiag, Finset.prod_eq_single l]
    · rw [Pi.mulSingle_eq_same]
    · intro a _ ha
      simp [Pi.mulSingle_eq_of_ne ha, kpComplexCharacter]
    · simp
  let ρ := complexCompletionCharacter hv (χ.infiniteComponent v)
  have hρ (z : ℂˣ) : (ρ z : ℂ) =
      kpComplexCharacter ((n : ℤ) * (k i - k j)) ((n : ℂ) * (e i - e j)) z := by
    change (χ.onIdeles ((Pᵥ).unitIdele z) : ℂ) = _
    rw [hχ.onIdeles_eq D c hA, kpRootPowerElement_complexPlace D c hv hA s hs]
    rw [← (kpComplexPlaceDiagonalLift D c hv s hs).map_pow]
    change θ (kpCorootTuple i j z ^ n) = _
    rw [map_pow, kpCorootTuple_apply, Pi.mulSingle_inv, map_mul, map_inv, hsingle, hsingle,
      ← div_eq_mul_inv, kpComplexCharacter_div_pow]
  let d : ComplexCharacterData :=
    { character := ρ
      weight := (n : ℤ) * (k i - k j)
      exponent := (n : ℂ) * (e i - e j)
      character_eq := fun z => by
        rw [hρ, kpComplexCharacter, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          Complex.cpow_mul_ofReal_nonneg (norm_nonneg (z : ℂ)), Real.rpow_two] }
  refine ⟨d, ?_, rfl, rfl⟩
  exact isComplexCharacterPresentation_complexCompletionCharacterData hv (χ.infiniteComponent v)

end Langlands.KazhdanPatterson
