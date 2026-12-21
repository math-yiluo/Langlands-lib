import Langlands.Covering.KazhdanPatterson.KPFixedCentreScalarAverage
import Langlands.Covering.KazhdanPatterson.KPSemisimpleLiftGeometry

/-! # Scalar integration on a lifted regular power orbit -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange TraceFormula QuotientIntegration JacquetLanglands
open Langlands.GeneralLinear (scalar)
open NormalizedTwoCocycle.Extension (projection projection_surjective sectionMap)
open _root_.MeasureTheory _root_.MeasureTheory.Measure _root_.Topology
open private power_orbit from Langlands.Covering.KazhdanPatterson.KPStarOrbitalAverage
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F : Type} [NormedField F] [ProperSpace F] {r n : ℕ}
    {A : Type*} [CommGroup A] (σ : CentralTwoCocycle (GeneralLinear r F) A)
local notation "G" => Langlands.GeneralLinear r F
local notation "Q" => (fun x : G => LeftQuotient (glCentralizer x))
local notation "E" => (NormalizedTwoCocycle.Extension σ)
local notation "p" => (projection σ)

/-- The cover-valued conjugate in the definition of the covered orbital integral. -/
def liftedPowerOrbit (x : G) (δ : E) (q : Q x) : E :=
  (sectionMap σ (Quotient.out q))⁻¹ * δ * sectionMap σ (Quotient.out q)

omit [ProperSpace F] in
theorem projection_liftedPowerOrbit {x : G} {δ : E} (hδ : p δ = x ^ n) (q : Q x) :
    p (liftedPowerOrbit σ x δ q) = (Quotient.out q)⁻¹ * x ^ n * Quotient.out q := by
  simp only [liftedPowerOrbit, map_mul, map_inv, NormalizedTwoCocycle.Extension.projection_sectionMap, hδ]

variable [LocallyCompactSpace (Langlands.GeneralLinear r F)] [SecondCountableTopology (Langlands.GeneralLinear r F)]
    [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
    (hp : IsLocalHomeomorph (projection σ)) (hA : ∀ a : A, a ^ n = 1)

omit [ProperSpace F] in
include hp hA in
theorem continuous_liftedPowerOrbit {x : G} (hx : IsRegularSemisimple (x ^ n))
    {δ : E} (hδ : p δ = x ^ n) : Continuous (liftedPowerOrbit σ x δ) := by
  have hj : Continuous (twistedOrbitFunction (MonoidHom.id G) x id) :=
    continuous_subtype_val.comp (regularSemisimpleOrbitHomeomorph x (kpRegular_of_regular_pow hx)).continuous
  have hc : Continuous (kpNthPowerLift σ n) := by
    apply (hp.isOpenMap.isQuotientMap hp.continuous (projection_surjective σ)).continuous_iff.mpr
    rw [show kpNthPowerLift σ n ∘ projection σ = fun y : E => y ^ n from
      funext fun y => (pow_eq_kpNthPowerLift σ hA y).symm]
    exact continuous_id.pow n
  let b := δ * (kpNthPowerLift σ n x)⁻¹
  have hb : b ∈ Subgroup.center E := by
    apply σ.ker_projection_le_center
    rw [MonoidHom.mem_ker]
    unfold b
    rw [map_mul, map_inv, projection_kpNthPowerLift, hδ, mul_inv_cancel]
  have he : liftedPowerOrbit σ x δ = fun q =>
      b * kpNthPowerLift σ n (twistedOrbitFunction (MonoidHom.id G) x id q) := by
    funext q
    let y := sectionMap σ (Quotient.out q)
    have hy : twistedOrbitFunction (MonoidHom.id G) x id q = p y⁻¹ * x * (p y⁻¹)⁻¹ := by
      rw [map_inv, inv_inv]
      exact congrArg (twistedOrbitFunction (MonoidHom.id G) x id) (Quotient.out_eq q).symm
    rw [hy, kpNthPowerLift_conj σ hA, inv_inv, ← mul_assoc, ← mul_assoc,
      ← Subgroup.mem_center_iff.mp hb y⁻¹, mul_assoc y⁻¹ b,
      show b * kpNthPowerLift σ n x = δ from inv_mul_cancel_right _ _]
    rfl
  rw [he]
  exact continuous_const.mul (hc.comp hj)

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]

include hp hA in
/-- Interchange a weighted scalar integral and a covered orbital integral at a lift
of a regular power. Only the weighted test needs joint continuity. -/
theorem coverOrbitalIntegral_swap_scalar (hr : 0 < r) (hn : 0 < n)
    {x : G} (hx : IsRegularSemisimple (x ^ n)) {δ : E} (hδ : p δ = x ^ n)
    (ν : Measure (Q x)) [IsFiniteMeasureOnCompacts ν] (m : Measure Fˣ) [IsFiniteMeasureOnCompacts m]
    (s : Fˣ → E) (hs : ∀ a, p (s a) = scalar (a ^ n)) (ω : Fˣ → ℂ)
    (u : E → ℂ) (hu : HasCompactSupport u)
    (hc : Continuous (fun t : Fˣ × E => u (s t.1 * t.2) * ω t.1))
    (U : E → ℂ) (he : ∀ y, (∃ z : G, p y = z ^ n) → U y = ∫ a, u (s a * y) * ω a ∂m) :
    coverOrbitalIntegral σ x δ ν U =
      ∫ a, coverOrbitalIntegral σ x δ ν (fun y => u (s a * y)) * ω a ∂m := by
  have : LocallyCompactSpace Fˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have : SecondCountableTopology Fˣ := Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
  have := leftQuotient_secondCountableTopology (glCentralizer x)
  have := leftQuotient_locallyCompactSpace (glCentralizer x)
  have : T2Space (Q x) := (regularSemisimpleOrbitHomeomorph x (kpRegular_of_regular_pow hx)).symm.t2Space
  let I (q : Q x) (a : Fˣ) := u (s a * liftedPowerOrbit σ x δ q) * ω a
  have hi : Continuous (Function.uncurry I) := hc.comp (continuous_snd.prodMk
    ((continuous_liftedPowerOrbit σ hp hA hx hδ).comp continuous_fst))
  have hk : HasCompactSupport (Function.uncurry I) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((proper_scalar_orbit_pow hr hn hx).isCompact_preimage (hu.image hp.continuous)) ?_
    rintro ⟨q,a⟩ h
    have h' : u (s a * liftedPowerOrbit σ x δ q) ≠ 0 :=
      left_ne_zero_of_mul (show u (s a * liftedPowerOrbit σ x δ q) * ω a ≠ 0 from h)
    refine ⟨_,subset_tsupport u h',?_⟩
    rw [map_mul, hs, projection_liftedPowerOrbit σ hδ]
    exact (power_orbit q a).symm
  have hswap := integral_integral_swap (μ := ν) (ν := m) (f := I)
    (hi.integrable_of_hasCompactSupport hk)
  refine Eq.trans ?_ (hswap.trans ?_)
  · apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    apply he (liftedPowerOrbit σ x δ q)
    refine ⟨(Quotient.out q)⁻¹ * x * Quotient.out q, ?_⟩
    rw [projection_liftedPowerOrbit σ hδ]
    simpa only [MulAut.conj_apply, inv_inv] using (map_pow (MulAut.conj (Quotient.out q)⁻¹) x n)
  · apply integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    unfold I
    rw [integral_mul_const]
    rfl

end Langlands.KazhdanPatterson.KPArchRadial
