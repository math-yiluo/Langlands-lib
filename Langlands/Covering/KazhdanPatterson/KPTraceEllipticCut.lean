import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits
import Langlands.Covering.KazhdanPatterson.KPTraceCommutingEllipticity
import Langlands.Covering.KazhdanPatterson.KPEllipticComparisonPair
import Langlands.BaseChange.EllipticTransfer

/-! # Restriction of the second auxiliary pair to the regular elliptic set -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory QuotientIntegration BaseChange TraceFormula HarmonicAnalysis
open JacquetLanglands (IsRegularSemisimple IsRegularElliptic)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open GeneralLinear (scalar)
open scoped Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
open private projection_central_scalar from Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] {r n : ℕ}
local notation "G" => GeneralLinear r F

section Cut
variable {E : Type} [TopologicalSpace E] (p : E → GeneralLinear r F) (hp : Continuous p)
  (f : SchwartzBruhat E) (hf : ∀ g, ¬ IsRegularSemisimple (p g) → f g = 0)

/-- Restrict a test with regular support to the inverse image of the elliptic set. -/
def kpTraceEllipticCut : SchwartzBruhat E :=
  cutOff f ((isOpen_regularElliptic F r).preimage hp)
    ((isOpen_setOf_isRegularSemisimple_and_not_isRegularElliptic r).preimage hp)
    (Set.disjoint_left.mpr fun _ h h' => h'.2 h) (by
      intro x hx
      by_cases he : IsRegularElliptic (p x)
      · exact Or.inl he
      · exact Or.inr ⟨Classical.byContradiction fun h => hx (hf x h), he⟩)

theorem kpTraceEllipticCut_apply (x : E) :
    kpTraceEllipticCut p hp f hf x = if IsRegularElliptic (p x) then f x else 0 := by
  simp only [kpTraceEllipticCut, coe_cutOff, Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq]

theorem kpTraceEllipticCut_support (x : E) (h : kpTraceEllipticCut p hp f hf x ≠ 0) :
    IsRegularElliptic (p x) := by
  by_contra he
  exact h (by rw [kpTraceEllipticCut_apply, ite_eq_right he])
end Cut

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem kpTrace_elliptic_scalar_iff (a : Fˣ) (x : G) :
    IsRegularElliptic (scalar a * x) ↔ IsRegularElliptic x := by
  have h (b : Fˣ) (y : G) (hy : IsRegularElliptic y) : IsRegularElliptic (scalar b * y) := by
    have hb : Commute (scalar b) y := Matrix.GeneralLinearGroup.scalar_commute _ _
    exact kpTrace_elliptic_of_commute hy (isRegularSemisimple_scalar_mul hy.1 b)
      (hb.symm.mul_right (Commute.refl _))
  exact ⟨fun hx => by simpa using h a⁻¹ _ hx, h a x⟩

variable {hn : (n : F) ≠ 0} {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
local notation "σ" => K.pointwiseMul (determinantTwist H c)
variable [MeasurableSpace (GeneralLinear r F)] [MeasurableSpace Fˣ]
  [TopologicalSpace (K.pointwiseMul (determinantTwist H c)).Extension]
  [MeasurableSpace (K.pointwiseMul (determinantTwist H c)).Extension]
  {μ : Measure Fˣ} {ν : Measure (Subgroup.center (K.pointwiseMul (determinantTwist H c)).Extension)}
  {ω : Fˣ →* ℂˣ} {P Q : Prop} (d : KPComparisonPair hn K H c ε μ ν ω P Q)
  (hq : Q) (hp : Continuous (projection (K.pointwiseMul (determinantTwist H c))))
set_option quotPrecheck false
local notation "f'" => kpTraceEllipticCut id continuous_id d.f (d.regular hq).1
local notation "u'" => kpTraceEllipticCut (projection σ) hp d.ft (d.regular hq).2

set_option maxHeartbeats 600000 in
/-- Restricting both tests to regular elliptic support preserves central-average matching. -/
theorem KPComparisonPair.ellipticCut_matching : AreKPCentralAverageMatching hn K H c ε μ ν ω f' u' := by
  intro η hε hη x hx m hm ht
  have he : IsRegularElliptic (x ^ n) ↔ IsRegularElliptic x :=
    ⟨fun h => kpTrace_elliptic_of_commute h (kpRegular_of_regular_pow hx)
      ((Commute.refl x).pow_left n), fun h => kpTrace_elliptic_power h hx⟩
  let b : ℂ := if IsRegularElliptic x then 1 else 0
  let y := kpTwistedStarMap hn K H c x
  have hlin : twistedOrbitFunction (MonoidHom.id G) x (glCentralAverage μ ω f') =
      fun z => b * twistedOrbitFunction (MonoidHom.id G) x (glCentralAverage μ ω d.f) z := by
    funext z
    induction z using Quotient.inductionOn with
    | h a =>
      rw [twistedOrbitFunction_mk, twistedOrbitFunction_mk, MonoidHom.id_apply,
        glCentralAverage, glCentralAverage, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      rw [kpTraceEllipticCut_apply, id_eq, kpTrace_elliptic_scalar_iff, BaseChange.isRegularElliptic_conj_iff]
      by_cases hel : IsRegularElliptic x <;> simp [b, hel]
  have hcov (a : (σ).Extension) : centerAverage ν η u' (a⁻¹ * y * a) =
      b * centerAverage ν η d.ft (a⁻¹ * y * a) := by
    rw [centerAverage, centerAverage, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    obtain ⟨t, htz⟩ := projection_central_scalar K H c z
    rw [kpTraceEllipticCut_apply, map_mul, ← htz, kpTrace_elliptic_scalar_iff,
      map_mul, map_mul, map_inv, BaseChange.isRegularElliptic_conj_iff, show projection σ y = x ^ n from
        projection_kpTwistedStarMap hn K H c x, he]
    by_cases hel : IsRegularElliptic x <;> simp [b, hel]
  have h := d.matching η hε hη x hx m hm ht
  change _ * coverOrbitalIntegral σ x y m _ = _ * orbitalIntegral x m _
  change _ * coverOrbitalIntegral σ x y m _ = _ * orbitalIntegral x m _ at h
  simp only [orbitalIntegral, twistedOrbitalIntegral, coverOrbitalIntegral, hlin, hcov,
    integral_const_mul] at h ⊢
  rw [mul_left_comm _ b, mul_left_comm _ b, h]

/-- A comparison pair with elliptic support at the second, distinct auxiliary place. -/
def KPComparisonPair.ellipticCut (hP : ¬ P) : KPComparisonPair hn K H c ε μ ν ω P Q where
  f := f'
  ft := u'
  matching := d.ellipticCut_matching hq hp
  supercusp h := (hP h).elim
  elliptic _ := ⟨kpTrace_elliptic_support (kpTraceEllipticCut_support _ _ _ _),
    kpTrace_cover_elliptic_support σ (kpTraceEllipticCut_support _ _ _ _)⟩
  regular _ := ⟨fun x hx => Classical.byContradiction fun h => hx ((kpTraceEllipticCut_support _ _ _ _ x h).1),
    fun x hx => Classical.byContradiction fun h => hx ((kpTraceEllipticCut_support _ _ _ _ x h).1)⟩

end Langlands.KazhdanPatterson
