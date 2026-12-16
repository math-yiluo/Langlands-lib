import Langlands.Covering.KazhdanPatterson.KPTraceComparisonStatement
import Langlands.BaseChange.EllipticLocusClopen
import Langlands.Representation.AffineGeneric.SelectionTest
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.MulChar.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Regular elliptic supercusp tests from residue characters -/

noncomputable section
namespace Langlands.KazhdanPatterson
open AffineGeneric GeneralLinear LevelZero ValuativeRel MeasureTheory HarmonicAnalysis
  JacquetLanglands BaseChange TraceFormula QuotientIntegration
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

private theorem gauss_affine {k : Type*} [Field k] [Fintype k] (ψ : AddChar k ℂ)
    {χ : MulChar k ℂ} (hχ : χ ≠ 1) (a : k) :
    ∑ b, χ b * ψ (b * a) = χ⁻¹ a * gaussSum χ ψ := by
  by_cases ha : a = 0
  · simp only [ha, mul_zero, AddChar.map_zero_eq_one, mul_one,
      MulChar.sum_eq_zero_of_ne_one hχ, MulChar.map_zero, zero_mul]
  · simpa only [gaussSum, AddChar.mulShift_apply, Units.val_mk0, mul_comm a] using
      gaussSum_mulShift_eq χ ψ (Units.mk0 a ha)

private theorem affine_fourier {k : Type*} [Field k] [Fintype k]
    {ψ : AddChar k ℂ} (hψ : ψ ≠ 1) {χ : MulChar k ℂ} (hχ : χ ≠ 1)
    {d : ℕ} (a : Fin d → k) :
    (gaussSum χ ψ ^ d)⁻¹ * ∑ r : Fin d → k, (∏ i, χ (r i)) * ψ (∑ i, r i * a i) =
      χ⁻¹ (∏ i, a i) := by
  have hg : gaussSum χ ψ ≠ 0 := gaussSum_ne_zero_of_nontrivial
    (by exact_mod_cast Fintype.card_ne_zero) hχ (AddChar.IsPrimitive.of_ne_one hψ)
  simp_rw [addChar_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b => χ b * ψ (b * a i))]
  simp_rw [gauss_affine ψ hχ]
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_comm (χ⁻¹ _), inv_mul_cancel_left₀ (pow_ne_zero _ hg)]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} [Fintype (Residue F)]

/-- A multiplicative Fourier average of affine generic tests. -/
def kpAffineEllipticTest (m : ℕ) (ϖ : Fˣ) (ψ : AddChar (Residue F) ℂ) (χ : MulChar (Residue F) ℂ) :
    SchwartzBruhat (GeneralLinear (m+1) F) :=
  (gaussSum χ ψ ^ (m+1))⁻¹ • ∑ r : Fin (m+1) → Residue F,
    (∏ i, χ (r i)) • affineGenericTest ϖ ψ r

namespace kpAffineEllipticTest
variable {ϖ : Fˣ} {ψ : AddChar (Residue F) ℂ} {χ : MulChar (Residue F) ℂ}

private theorem formula (g : GeneralLinear (m+1) F) :
    kpAffineEllipticTest m ϖ ψ χ g = (gaussSum χ ψ ^ (m+1))⁻¹ *
      ∑ r : Fin (m+1) → Residue F, (∏ i, χ (r i)) * testFunction ϖ ψ r g := by
  simp only [kpAffineEllipticTest, Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, affineGenericTest_apply]

theorem value (hψ : ψ ≠ 1) (hχ : χ ≠ 1) {g : GeneralLinear (m+1) F}
    (hg : g ∈ iwahoriRadical m) : kpAffineEllipticTest m ϖ ψ χ g = χ⁻¹ (coordProd ϖ g) := by
  rw [formula]
  simp only [testFunction_of_mem _ _ _ hg, affineForm]
  exact affine_fourier hψ hχ (groupCoord ϖ g)

theorem outside {g : GeneralLinear (m+1) F} (hg : g ∉ iwahoriRadical m) :
    kpAffineEllipticTest m ϖ ψ χ g = 0 := by
  simp only [formula, testFunction_of_not_mem _ _ _ hg, mul_zero, Finset.sum_const_zero]

theorem cusp (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hψ : ψ ≠ 1) :
    HasVanishingConstantTerms ⇑(kpAffineEllipticTest m ϖ ψ χ) := by
  rw [show ⇑(kpAffineEllipticTest m ϖ ψ χ) = _ from funext (formula (ϖ := ϖ) (ψ := ψ) (χ := χ))]
  refine (hasVanishingConstantTerms_sum Finset.univ (fun (r : Fin (m+1) → Residue F) g =>
    (∏ i, χ (r i)) * testFunction ϖ ψ r g) ?_).const_mul _
  intro r _
  by_cases hr : ∀ i, r i ≠ 0
  · exact (hasVanishingConstantTerms_testFunction ψ r hϖ hψ hr).const_mul _
  · push Not at hr
    obtain ⟨i, hi⟩ := hr
    have hz : ∏ j, χ (r j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, MulChar.map_zero])
    simp only [hz, zero_mul]
    exact hasVanishingConstantTerms_zero

omit [Fintype (Residue F)] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem coordProd_pow (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    {g : GeneralLinear (m+1) F} (hg : g ∈ iwahoriRadical m) (n : ℕ) :
    coordProd ϖ (g ^ n) = (n : Residue F) ^ (m+1) * coordProd ϖ g := by
  have hh (d : ℕ) (i : Fin (m+1)) : groupCoord ϖ (g ^ d) i = (d : Residue F) * groupCoord ϖ g i := by
    induction d with
    | zero => rw [pow_zero, groupCoord_one, Nat.cast_zero, zero_mul]
    | succ d ih =>
      rw [pow_succ, groupCoord_mul hϖ (pow_mem hg d) hg, ih, Nat.cast_succ, add_mul, one_mul]
  simp only [coordProd, hh, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem support [CharZero F] (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    (hψ : ψ ≠ 1) (hχ : χ ≠ 1) {g : GeneralLinear (m+1) F}
    (hg : kpAffineEllipticTest m ϖ ψ χ g ≠ 0) :
    g ∈ iwahoriRadical m ∧ IsRegularElliptic g ∧
      ∀ n : ℕ, (n : Residue F) ≠ 0 → IsRegularElliptic (g ^ n) := by
  have h : g ∈ iwahoriRadical m := Classical.byContradiction fun hh => hg (outside hh)
  have hd : coordProd ϖ g ≠ 0 := fun he => hg (by rw [value hψ hχ h, he, MulChar.map_zero])
  refine ⟨h, isRegularElliptic_of_coordProd_ne_zero hϖ h hd, fun n hn =>
    isRegularElliptic_of_coordProd_ne_zero hϖ (pow_mem h n) ?_⟩
  rw [coordProd_pow hϖ h]
  exact mul_ne_zero (pow_ne_zero _ hn) hd

theorem vanishing [CharZero F] (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    (hψ : ψ ≠ 1) (hχ : χ ≠ 1) :
    HasVanishingNonEllipticOrbitalIntegrals (kpAffineEllipticTest m ϖ ψ χ) := by
  intro x _ hx ν _ _
  have hz : twistedOrbitFunction (MonoidHom.id _) x (kpAffineEllipticTest m ϖ ψ χ) = fun _ => 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h z =>
      change kpAffineEllipticTest m ϖ ψ χ (z⁻¹ * x * z) = 0
      by_contra hn
      have he := (support hϖ hψ hχ hn).2.1
      rw [BaseChange.isRegularElliptic_conj_iff] at he
      exact hx he
  rw [orbitalIntegral, twistedOrbitalIntegral, hz, integral_zero]

open scoped ComplexOrder in
theorem orbital_ne_zero [CharZero F] (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    (hψ : ψ ≠ 1) (hχ : χ ≠ 1)
    [MeasurableSpace (GeneralLinear (m+1) F)] [BorelSpace (GeneralLinear (m+1) F)]
    {g : GeneralLinear (m+1) F} (hg : g ∈ iwahoriRadical m) (hd : coordProd ϖ g ≠ 0)
    (μ : Measure (GeneralLinear (m+1) F)) [μ.IsHaarMeasure]
    (μg : Measure (glCentralizer g)) [μg.IsHaarMeasure] [μg.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (glCentralizer g))) (hc : IsCompatible (glCentralizer g) μ μg ν) :
    orbitalIntegral g ν (kpAffineEllipticTest m ϖ ψ χ) ≠ 0 := by
  obtain rfl : ‹MeasurableSpace (GeneralLinear (m+1) F)› = borel _ := BorelSpace.measurable_eq
  let u := affineGenericTest (m := m) ϖ (1 : AddChar (Residue F) ℂ) 0
  have he : twistedOrbitFunction (MonoidHom.id _) g (kpAffineEllipticTest m ϖ ψ χ) =
      fun q => χ⁻¹ (coordProd ϖ g) * twistedOrbitFunction (MonoidHom.id _) g u q := by
    funext q
    induction q using Quotient.inductionOn with
    | h z =>
      change kpAffineEllipticTest m ϖ ψ χ (z⁻¹ * g * z) = χ⁻¹ (coordProd ϖ g) * u (z⁻¹ * g * z)
      by_cases hz : z⁻¹ * g * z ∈ iwahoriRadical m
      · rw [value hψ hχ hz, coordProd_conj hϖ hg hz, affineGenericTest_one_of_mem ϖ hz, mul_one]
      · rw [outside hz, affineGenericTest_one_of_not_mem ϖ hz, mul_zero]
  have hu (x) : 0 ≤ u x := by
    by_cases hx : x ∈ iwahoriRadical m
    · rw [affineGenericTest_one_of_mem ϖ hx]
      exact zero_le_one
    · rw [affineGenericTest_one_of_not_mem ϖ hx]
  have hp : 0 < u g := by rw [affineGenericTest_one_of_mem ϖ hg]; exact zero_lt_one
  have hrs := isRegularSemisimple_of_coordProd_ne_zero hϖ hg hd
  rw [orbitalIntegral, twistedOrbitalIntegral, he, integral_const_mul]
  exact mul_ne_zero (MulChar.apply_ne_zero_iff.mpr (isUnit_iff_ne_zero.mpr hd))
    (orbitalIntegralPositivity F (m+1) μ inferInstance u g hrs hu hp μg ν hc).ne'

end kpAffineEllipticTest

/-- An elliptically supported supercusp form, nonzero on orbits throughout its nonzero set. -/
def KPAffineEllipticTestStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (a : Residue F), a ≠ 0 → a ≠ 1 → ∀ m : ℕ,
    letI : MeasurableSpace (GeneralLinear (m+1) F) := borel _
    haveI : BorelSpace (GeneralLinear (m+1) F) := ⟨rfl⟩
    ∃ f : SchwartzBruhat (GeneralLinear (m+1) F), (∃ g, f g = 1) ∧
      IsGLSupercuspForm f ∧ HasVanishingNonEllipticOrbitalIntegrals f ∧
      ∀ g, f g ≠ 0 → g ∈ iwahoriRadical m ∧ IsRegularElliptic g ∧
        (∀ n : ℕ, (n : Residue F) ≠ 0 → IsRegularElliptic (g ^ n)) ∧
        ∀ (μ : Measure (GeneralLinear (m+1) F)) [μ.IsHaarMeasure]
          (μg : Measure (glCentralizer g)) [μg.IsHaarMeasure] [μg.IsMulRightInvariant]
          (ν : Measure (LeftQuotient (glCentralizer g))),
          IsCompatible (glCentralizer g) μ μg ν → orbitalIntegral g ν f ≠ 0

theorem exists_kpAffineEllipticTest : KPAffineEllipticTestStatement := by
  intro F _ _ _ _ _ a ha ha' m
  classical
  let : MeasurableSpace (GeneralLinear (m+1) F) := borel _
  have : BorelSpace (GeneralLinear (m+1) F) := ⟨rfl⟩
  let := Fintype.ofFinite (Residue F)
  have : NeZero ((Monoid.exponent (Residue F)ˣ : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨χ, hx⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Residue F) ℂ ha'
  have hχ : χ ≠ 1 := fun he => hx (he ▸ MulChar.one_apply (isUnit_iff_ne_zero.mpr ha))
  obtain ⟨ϖ, hϖ⟩ := Iwasawa.exists_isUniformizingElement F
  obtain ⟨ψ, hψ⟩ := exists_addChar_ne_one (k := Residue F)
  refine ⟨kpAffineEllipticTest m ϖ ψ χ, ?_, ?_, kpAffineEllipticTest.vanishing hϖ hψ hχ, ?_⟩
  · obtain ⟨g,hg,hd⟩ := selectionSet_nonempty (m := m) hϖ 1
    exact ⟨g, by rw [kpAffineEllipticTest.value hψ hχ hg, hd, map_one]⟩
  · intro B hB μ hμ
    exact (kpAffineEllipticTest.cusp (m := m) (χ := χ) hϖ hψ B hB μ hμ).2
  · intro g hg
    obtain ⟨hi, he, hp⟩ := kpAffineEllipticTest.support hϖ hψ hχ hg
    have hd : coordProd ϖ g ≠ 0 := fun h => hg (by
      rw [kpAffineEllipticTest.value hψ hχ hi, h, MulChar.map_zero])
    exact ⟨hi, he, hp, kpAffineEllipticTest.orbital_ne_zero hϖ hψ hχ hi hd⟩

end Langlands.KazhdanPatterson
