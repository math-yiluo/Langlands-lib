import Langlands.Covering.KazhdanPatterson.KPAffineTamePower
import Langlands.Covering.KazhdanPatterson.KPAffineEllipticTest
import Langlands.Covering.KazhdanPatterson.KPEllipticPowerFiber
import Langlands.Covering.KazhdanPatterson.KPTraceCommutingEllipticity
import Langlands.Covering.KazhdanPatterson.KPStarPullbackTest
import Langlands.Group.GL.DeterminantNormDegree
import Langlands.Representation.Hecke.TestFunction

/-! # Pulling the affine elliptic test back along tame powers -/

noncomputable section
namespace Langlands.KazhdanPatterson
open AffineGeneric GeneralLinear ValuativeRel MeasureTheory HarmonicAnalysis
  JacquetLanglands BaseChange TraceFormula QuotientIntegration Hecke
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
local notation "G" => GeneralLinear (m+1) F

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem kpAffine_scalar_pow (a : rootsOfUnity n F) (x : G) :
    (scalar a.val * x) ^ n = x ^ n := by
  rw [Commute.mul_pow (show Commute (scalar a.val) x from Matrix.GeneralLinearGroup.scalar_commute _ _),
    ← map_pow, show a.val ^ n = 1 from a.property, map_one, one_mul]

private theorem unique_translate (hn : (n : Residue F) ≠ 0) {x : G} {a b : rootsOfUnity n F}
    (ha : scalar a.val * x ∈ iwahoriRadical m) (hb : scalar b.val * x ∈ iwahoriRadical m) :
    a = b := by
  have he := (kpAffineTamePower hn m).injOn ha hb
    ((kpAffine_scalar_pow a x).trans (kpAffine_scalar_pow b x).symm)
  exact Subtype.ext (GeneralLinear.scalar_injective (Nat.succ_pos m) (mul_right_cancel he))

variable [Fintype (Residue F)] {ϖ : Fˣ} {ψ : AddChar (Residue F) ℂ} {χ : MulChar (Residue F) ℂ}

/-- A sum of scalar translates, with a common character factor from the power map. -/
def kpAffinePowerTest (m n : ℕ) [Fintype (rootsOfUnity n F)] (ϖ : Fˣ)
    (ψ : AddChar (Residue F) ℂ) (χ : MulChar (Residue F) ℂ) : SchwartzBruhat (GeneralLinear (m+1) F) :=
  χ⁻¹ ((n : Residue F) ^ (m+1)) • ∑ a : rootsOfUnity n F,
    TestFunction.leftTranslate (scalar a.val)⁻¹ (kpAffineEllipticTest m ϖ ψ χ)

namespace kpAffinePowerTest
variable [NeZero n]

theorem exists_translate [CharZero F] (hζ : (primitiveRoots n F).Nonempty)
    (hn : (n : Residue F) ≠ 0) (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    (hψ : ψ ≠ 1) (hχ : χ ≠ 1) {x : G}
    (hx : kpAffineEllipticTest m ϖ ψ χ (x ^ n) ≠ 0) :
    ∃ a : rootsOfUnity n F, scalar a.val * x ∈ iwahoriRadical m := by
  obtain ⟨hg, he, _⟩ := kpAffineEllipticTest.support hϖ hψ hχ hx
  have hx' := kpTrace_elliptic_of_commute he (kpRegular_of_regular_pow he.1)
    ((Commute.refl x).pow_left n)
  obtain ⟨y, hy, hxy⟩ := (kpAffineTamePower hn m).surjOn hg
  obtain ⟨a, ha⟩ := EllipticStar.eq_scalar_mul_of_pow_eq (Nat.succ_pos m) hζ hx' he.1 (t := y) hxy
  exact ⟨a, ha ▸ hy⟩

variable [Fintype (rootsOfUnity n F)]

omit [NeZero n] in
private theorem formula (x : G) :
    kpAffinePowerTest m n ϖ ψ χ x = χ⁻¹ ((n : Residue F) ^ (m+1)) *
      ∑ a : rootsOfUnity n F, kpAffineEllipticTest m ϖ ψ χ (scalar a.val * x) := by
  simp only [kpAffinePowerTest, Submodule.coe_smul, Submodule.coe_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, TestFunction.leftTranslate_apply, inv_inv]

theorem value [CharZero F] (hζ : (primitiveRoots n F).Nonempty)
    (hn : (n : Residue F) ≠ 0) (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    (hψ : ψ ≠ 1) (hχ : χ ≠ 1) (x : G) :
    kpAffinePowerTest m n ϖ ψ χ x = kpAffineEllipticTest m ϖ ψ χ (x ^ n) := by
  classical
  rw [formula]
  by_cases h : ∃ a : rootsOfUnity n F, scalar a.val * x ∈ iwahoriRadical m
  · obtain ⟨a,ha⟩ := h
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (fun b _ hba =>
      kpAffineEllipticTest.outside fun hb => hba (unique_translate hn hb ha)),
      ← kpAffine_scalar_pow a x, kpAffineEllipticTest.value hψ hχ (pow_mem ha n),
      kpAffineEllipticTest.value hψ hχ ha, kpAffineEllipticTest.coordProd_pow hϖ ha, map_mul]
  · have hz : kpAffineEllipticTest m ϖ ψ χ (x ^ n) = 0 :=
      Classical.byContradiction fun hx => h (exists_translate hζ hn hϖ hψ hχ hx)
    rw [hz, Finset.sum_eq_zero (fun a _ => kpAffineEllipticTest.outside (fun ha => h ⟨a,ha⟩)),
      mul_zero]

omit [NeZero n] in
theorem cusp (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hψ : ψ ≠ 1) :
    HasVanishingConstantTerms ⇑(kpAffinePowerTest m n ϖ ψ χ) := by
  rw [show ⇑(kpAffinePowerTest m n ϖ ψ χ) = _ from funext (formula (m := m) (n := n)
    (ϖ := ϖ) (ψ := ψ) (χ := χ))]
  exact (hasVanishingConstantTerms_sum Finset.univ
    (fun (a : rootsOfUnity n F) x => kpAffineEllipticTest m ϖ ψ χ (scalar a.val * x))
    (fun a _ => (kpAffineEllipticTest.cusp hϖ hψ).comp_mul_left (scalar a.val))).const_mul _

variable [CharZero F] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : Residue F) ≠ 0)
  (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hψ : ψ ≠ 1) (hχ : χ ≠ 1)
include hζ hn hϖ hψ hχ

theorem support {x : G} (hx : kpAffinePowerTest m n ϖ ψ χ x ≠ 0) :
    IsRegularElliptic x ∧ IsRegularElliptic (x ^ n) := by
  rw [value hζ hn hϖ hψ hχ] at hx
  have he := (kpAffineEllipticTest.support hϖ hψ hχ hx).2.1
  exact ⟨kpTrace_elliptic_of_commute he (kpRegular_of_regular_pow he.1)
    ((Commute.refl x).pow_left n), he⟩

theorem vanishing : HasVanishingNonEllipticOrbitalIntegrals (kpAffinePowerTest m n ϖ ψ χ) := by
  intro x _ hx ν _ _
  have hz : twistedOrbitFunction (MonoidHom.id _) x (kpAffinePowerTest m n ϖ ψ χ) = fun _ => 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h z =>
      change kpAffinePowerTest m n ϖ ψ χ (z⁻¹ * x * z) = 0
      by_contra h
      have he := (support hζ hn hϖ hψ hχ h).1
      rw [BaseChange.isRegularElliptic_conj_iff] at he
      exact hx he
  rw [orbitalIntegral, twistedOrbitalIntegral, hz, integral_zero]

private theorem constant_on_orbit {x z : G} (hx : kpAffinePowerTest m n ϖ ψ χ x ≠ 0)
    (hz : kpAffinePowerTest m n ϖ ψ χ (z⁻¹ * x * z) ≠ 0) :
    kpAffinePowerTest m n ϖ ψ χ (z⁻¹ * x * z) = kpAffinePowerTest m n ϖ ψ χ x := by
  have hc : (z⁻¹ * x * z) ^ n = z⁻¹ * x ^ n * z := by
    simpa only [inv_inv] using conj_pow (a := z⁻¹) (b := x) (i := n)
  simp only [value hζ hn hϖ hψ hχ, hc] at hx hz ⊢
  have hi := (kpAffineEllipticTest.support hϖ hψ hχ hx).1
  have hj := (kpAffineEllipticTest.support hϖ hψ hχ hz).1
  rw [kpAffineEllipticTest.value hψ hχ hi, kpAffineEllipticTest.value hψ hχ hj,
    coordProd_conj hϖ hi hj]

open scoped ComplexOrder in
theorem orbital_ne_zero [MeasurableSpace (GeneralLinear (m+1) F)] [BorelSpace (GeneralLinear (m+1) F)]
    {x : G} (hx : kpAffinePowerTest m n ϖ ψ χ x ≠ 0)
    (μ : Measure G) [μ.IsHaarMeasure]
    (μx : Measure (glCentralizer x)) [μx.IsHaarMeasure] [μx.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (glCentralizer x))) (hc : IsCompatible (glCentralizer x) μ μx ν) :
    orbitalIntegral x ν (kpAffinePowerTest m n ϖ ψ χ) ≠ 0 := by
  classical
  obtain rfl : ‹MeasurableSpace G› = borel _ := BorelSpace.measurable_eq
  let f := kpAffinePowerTest m n ϖ ψ χ
  let b (v : ℂ) : ℂ := if v = 0 then 0 else 1
  let u : SchwartzBruhat G := ⟨b ∘ f, f.property.1.comp b, f.hasCompactSupport.comp_left (by simp [b])⟩
  have he : twistedOrbitFunction (MonoidHom.id _) x f =
      fun q => f x * twistedOrbitFunction (MonoidHom.id _) x u q := by
    funext q
    induction q using Quotient.inductionOn with
    | h z =>
      change f (z⁻¹ * x * z) = f x * b (f (z⁻¹ * x * z))
      by_cases hz : f (z⁻¹ * x * z) = 0
      · simp [b, hz]
      · rw [show b (f (z⁻¹ * x * z)) = 1 from ite_eq_right hz, mul_one]
        exact constant_on_orbit hζ hn hϖ hψ hχ hx hz
  have hu (y) : 0 ≤ u y := by
    change 0 ≤ b (f y)
    unfold b
    split <;> simp
  have hp : 0 < u x := by
    change 0 < b (f x)
    rw [show b (f x) = 1 from ite_eq_right hx]; exact zero_lt_one
  have hrs := (support hζ hn hϖ hψ hχ hx).1.1
  change orbitalIntegral x ν f ≠ 0
  rw [orbitalIntegral, twistedOrbitalIntegral, he, integral_const_mul]
  exact mul_ne_zero hx (orbitalIntegralPositivity F (m+1) μ inferInstance u x hrs hu hp μx ν hc).ne'

end kpAffinePowerTest

/-- The affine test pulled back by a tame power has vanishing constant terms
and nonvanishing orbital integrals on its regular elliptic support. -/
def KPAffinePowerTestStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Fintype (Residue F)] {n : ℕ} [NeZero n] [Fintype (rootsOfUnity n F)],
    (primitiveRoots n F).Nonempty → (n : Residue F) ≠ 0 →
    ∀ (m : ℕ) (ϖ : Fˣ) (ψ : AddChar (Residue F) ℂ) (χ : MulChar (Residue F) ℂ),
    Iwasawa.IsUniformizingElement (valuation F) ϖ → ψ ≠ 1 → χ ≠ 1 →
    letI : MeasurableSpace (GeneralLinear (m+1) F) := borel _
    haveI : BorelSpace (GeneralLinear (m+1) F) := ⟨rfl⟩
    let f := kpAffinePowerTest m n ϖ ψ χ
    (∀ x, f x = kpAffineEllipticTest m ϖ ψ χ (x ^ n)) ∧ (∃ x, f x = 1) ∧
      IsGLSupercuspForm f ∧ HasVanishingNonEllipticOrbitalIntegrals f ∧
      ∀ g, f g ≠ 0 → IsRegularElliptic g ∧ IsRegularElliptic (g ^ n) ∧
        ∀ (μ : Measure (GeneralLinear (m+1) F)) [μ.IsHaarMeasure]
          (μg : Measure (glCentralizer g)) [μg.IsHaarMeasure] [μg.IsMulRightInvariant]
          (ν : Measure (LeftQuotient (glCentralizer g))),
          IsCompatible (glCentralizer g) μ μg ν → orbitalIntegral g ν f ≠ 0

theorem kpAffinePowerTest_properties : KPAffinePowerTestStatement := by
  intro F _ _ _ _ _ _ n _ _ hζ hn m ϖ ψ χ hϖ hψ hχ
  let : MeasurableSpace (GeneralLinear (m+1) F) := borel _
  have : BorelSpace (GeneralLinear (m+1) F) := ⟨rfl⟩
  refine ⟨kpAffinePowerTest.value hζ hn hϖ hψ hχ, ?_, ?_,
    kpAffinePowerTest.vanishing hζ hn hϖ hψ hχ, ?_⟩
  · obtain ⟨g,hg,hd⟩ := selectionSet_nonempty (m := m) hϖ 1
    obtain ⟨x,_,hx⟩ := (kpAffineTamePower hn m).surjOn hg
    change x ^ n = g at hx
    exact ⟨x, by rw [kpAffinePowerTest.value hζ hn hϖ hψ hχ, hx,
      kpAffineEllipticTest.value hψ hχ hg, hd, map_one]⟩
  · intro B hB μ hμ
    exact (kpAffinePowerTest.cusp (n := n) (m := m) (χ := χ) hϖ hψ B hB μ hμ).2
  · intro g hg
    obtain ⟨he,hp⟩ := kpAffinePowerTest.support hζ hn hϖ hψ hχ hg
    exact ⟨he,hp,kpAffinePowerTest.orbital_ne_zero hζ hn hϖ hψ hχ hg⟩

end Langlands.KazhdanPatterson
