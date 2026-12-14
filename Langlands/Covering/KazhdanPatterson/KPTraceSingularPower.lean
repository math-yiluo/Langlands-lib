import Langlands.Covering.KazhdanPatterson.KPTraceLocalShift
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits
import Langlands.Covering.KazhdanPatterson.KPStarPullbackTest
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform

/-! # Vanishing at elliptic elements with singular power -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter _root_.Topology MeasureTheory QuotientIntegration BaseChange JacquetLanglands
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open TraceFormula (orbitalIntegral twistedCentralizer twistedOrbitFunction twistedOrbitFunction_mk)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

variable {F : Type} [Field F] {r n : ℕ}
local notation "G" => GeneralLinear r F

theorem kpTraceShift.centralizer {x y : G} {c : F} (h : kpTraceShift x y c) :
    glCentralizer x = glCentralizer y := by
  ext g
  change g⁻¹ * x * g = x ↔ g⁻¹ * y * g = y
  have he := h.conj g
  unfold kpTraceShift at h he
  rw [← Units.val_inj, ← Units.val_inj, he, h, add_left_inj]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Vanishing for every regular right invariant measure on the centralizer quotient. -/
def kpTraceOrbitalZero (x : G) (f : G → ℂ) : Prop :=
  ∀ ν : Measure (LeftQuotient (glCentralizer x)), ν.Regular →
    (∀ g, MeasurePreserving (rightTranslate (glCentralizer x) g) ν ν) → orbitalIntegral x ν f = 0

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem orbital_out (x : G) (ν : Measure (LeftQuotient (glCentralizer x))) (f : G → ℂ) :
    orbitalIntegral x ν f = ∫ z, f ((Quotient.out z)⁻¹ * x * Quotient.out z) ∂ν := by
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    have he := twistedOrbitFunction_mk (MonoidHom.id G) x f (Quotient.out z)
    rw [Quotient.out_eq] at he
    exact he

theorem kpTraceOrbitalZero.transport {x y : G} {f : G → ℂ} (h : kpTraceOrbitalZero y f)
    (e : glCentralizer x = glCentralizer y) (hf : ∀ g : G, f (g⁻¹ * y * g) = f (g⁻¹ * x * g)) :
    kpTraceOrbitalZero x f := by
  intro ν hν hr
  have he := h (transportOrbitalMeasure e ν) (transportOrbitalMeasure_regular e hν)
    (transportOrbitalMeasure_right e hr)
  rw [orbital_out] at he ⊢
  let I := fun (S : Subgroup G) (μ : Measure (LeftQuotient S)) =>
    ∫ z, f ((Quotient.out z)⁻¹ * y * Quotient.out z) ∂μ
  have hI (S T : Subgroup G) (hst : S = T) (μ : Measure (LeftQuotient S)) :
      I T (transportOrbitalMeasure hst μ) = I S μ := by subst T; rfl
  refine Eq.trans ?_ ((hI _ _ e ν).symm.trans he)
  exact integral_congr_ae (Eventually.of_forall fun z => (hf (Quotient.out z)).symm)

variable [CharZero F] [NeZero n] [MeasurableSpace Fˣ]

set_option maxHeartbeats 800000 in
/-- Matching at regular powers forces the linear orbital integral to vanish at
regular elliptic elements with singular power if the covering test avoids the
singular set. -/
theorem kpTrace_singular_power (hr : 0 < r)
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    [TopologicalSpace σ.Extension] [MeasurableSpace (Subgroup.center σ.Extension)]
    (hp : Continuous (projection σ)) (starLift : G → σ.Extension)
    (hstar : ∀ y, projection σ (starLift y) = y ^ n)
    (μ : Measure Fˣ) (ω : Fˣ →* ℂˣ) (μt : Measure (Subgroup.center (σ).Extension)) (η : Subgroup.center (σ).Extension →* ℂˣ)
    {f : G → ℂ} (hf : IsLocallyConstant f) (hfc : HasCompactSupport f)
    {ft : (σ).Extension → ℂ} (ht : IsLocallyConstant ft) (htc : HasCompactSupport ft)
    (hs : ∀ g, ¬ IsRegularSemisimple (projection σ g) → ft g = 0)
    (hm : ∀ y : G, IsRegularSemisimple (y ^ n) →
      KPHeckeIntegralIdentity σ (glCentralAverage μ ω f) (centerAverage μt η ft) y (starLift y))
    (x : G) (hx : IsRegularElliptic x) (hpow : ¬ IsRegularSemisimple (x ^ n)) :
    kpTraceOrbitalZero x (glCentralAverage μ ω f) := by
  have hcl : IsClosed (Function.support ft) := (ht.isOpen_fiber 0).isClosed_compl
  have ht' : IsCompact (Function.support ft) := hcl.closure_eq ▸ (show IsCompact (closure (Function.support ft)) from htc)
  have hreg : ∀ y ∈ projection σ '' Function.support ft, IsRegularSemisimple y := by
    rintro _ ⟨g, hg, rfl⟩
    exact Classical.byContradiction fun h => hg (hs g h)
  have hnear := (continuous_pow n).continuousAt.eventually
    (kpTrace_avoid_singular hr (ht'.image hp) hreg (x ^ n) hpow)
  obtain ⟨y, t, hy, hshift, he, hval⟩ := exists_kpTraceShift (n := n) hr x hx
    (eventually_mem_set.mp hnear) μ ω hf hfc
  refine kpTraceOrbitalZero.transport ?_ hshift.centralizer hval
  intro ν hν hright
  have hz (g : G) : centerAverage μt η ft
      ((sectionMap σ g)⁻¹ * starLift y * sectionMap σ g) = 0 := by
    unfold centerAverage
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun z => by
      apply mul_eq_zero_of_left
      by_contra h
      have hcentral : projection σ z.val ∈ Subgroup.center G := by
        apply Subgroup.mem_center_iff.mpr
        intro u
        simpa only [map_mul, projection_sectionMap] using
          congrArg (projection σ) (Subgroup.mem_center_iff.mp z.property (sectionMap σ u))
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hcentral
      obtain ⟨a, ha⟩ := hcentral
      apply hy a g
      refine ⟨_, h, ?_⟩
      rw [map_mul, map_mul, map_mul, map_inv, projection_sectionMap, hstar, ha]
  have hz' : coverOrbitalIntegral σ y (starLift y) ν (centerAverage μt η ft) = 0 := by
    unfold coverOrbitalIntegral
    exact integral_eq_zero_of_ae (Eventually.of_forall fun z => hz (Quotient.out z))
  have heq := hm y he.1 ν hν hright
  rw [hz', mul_zero] at heq
  exact (mul_eq_zero.mp heq.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr (kpWeylDiscriminantFactor_pos (kpRegular_of_regular_pow he.1)).ne')

end Langlands.KazhdanPatterson
