import Langlands.Covering.KazhdanPatterson.KPArchJointFubini
import Langlands.Covering.KazhdanPatterson.KPSemisimpleLiftGeometry

/-! # Proper regular orbits and the corrected power on a single quotient -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open BaseChange JacquetLanglands TraceFormula QuotientIntegration KTheory NumberField
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open _root_.Topology
attribute [local instance] trivialCoefficientAction

section Local
variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
  {r n : ℕ} [LocallyCompactSpace (GeneralLinear r F)] [SigmaCompactSpace (GeneralLinear r F)]
local notation "G" => GeneralLinear r F

private theorem proper_orbit_out (y : G) (hy : IsRegularSemisimple y)
    (H : Subgroup G) (hH : glCentralizer y = H) :
    IsProperMap (fun q : LeftQuotient H => (Quotient.out q)⁻¹ * y * Quotient.out q) := by
  subst H
  let e := regularSemisimpleOrbitHomeomorph y hy
  have h : (fun q : LeftQuotient (glCentralizer y) => (Quotient.out q)⁻¹ * y * Quotient.out q) =
      Subtype.val ∘ e := by
    funext q
    exact congrArg (fun z => (e z : G)) (Quotient.out_eq q)
  rw [h]
  exact (isClosed_regularSemisimpleOrbit y hy).isClosedEmbedding_subtypeVal.isProperMap.comp e.isProperMap

/-- Both the root orbit and its pointwise power are proper on the same quotient. -/
theorem proper_orbit_pair (y : G) (hy : IsRegularSemisimple (y ^ n)) :
    let p := twistedOrbitFunction (MonoidHom.id G) y id
    IsProperMap p ∧ IsProperMap (fun q => (p q) ^ n) := by
  let p := twistedOrbitFunction (MonoidHom.id G) y id
  have hp : Continuous p := by
    apply (leftQuotient_isOpenQuotientMap (glCentralizer y)).isQuotientMap.continuous_iff.mpr
    exact (continuous_inv.mul continuous_const).mul continuous_id
  have hpow : IsProperMap (fun q => p q ^ n) := by
    have he : (fun q => p q ^ n) =
        fun q => (Quotient.out q)⁻¹ * y ^ n * Quotient.out q := by
      funext q
      have hq : (Quotient.out q)⁻¹ * y * Quotient.out q = p q := congrArg p (Quotient.out_eq q)
      rw [← hq]
      simpa using (map_pow (MulAut.conj (Quotient.out q)⁻¹) y n).symm
    rw [he]
    exact proper_orbit_out _ hy _ (glCentralizer_pow_of_regular hy)
  exact ⟨isProperMap_of_comp_of_t2 hp (continuous_id.pow n) hpow,hpow⟩

end Local

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ 2 c)
  (x : GeneralLinear 2 K) (v : NumberField.InfinitePlace K)
local notation "w" => (Sum.inr v : NumberFieldPlace K)
local notation "F" => placeCompletion K w
local notation "L" => GeneralLinear 2 F
local notation "b" => baseChange K F 2 x
local notation "Q" => LeftQuotient (glCentralizer b)
local notation "σ" => C.datum.localCocycle w
local notation "E" => (σ).Extension

/-- The matrix in the ordinary orbital integrand. -/
def linearOrbit : Q → L := twistedOrbitFunction (MonoidHom.id L) b id

theorem linearPlace_topology : LocallyCompactSpace L ∧ SecondCountableTopology L := by
  have h (k : Type) [RCLike k] (e : L ≃ₜ* GeneralLinear 2 k) :
      LocallyCompactSpace L ∧ SecondCountableTopology L := by
    have : LocallyCompactSpace (GeneralLinear 2 k) := Units.isOpenEmbedding_val.locallyCompactSpace
    exact ⟨e.toHomeomorph.isOpenEmbedding.locallyCompactSpace, e.toHomeomorph.secondCountableTopology⟩
  rcases v.isReal_or_isComplex with hv | hv
  · exact h ℝ (realLinearIso hv)
  · exact h ℂ (complexLinearIso hv)

theorem orbitQuotient_topology : T2Space Q ∧ SecondCountableTopology Q ∧ SigmaCompactSpace Q := by
  have : T2Space F := inferInstanceAs (T2Space v.Completion)
  obtain ⟨hl,hs⟩ := linearPlace_topology v
  have hc : IsClosed (glCentralizer b : Set L) := by
    rw [glCentralizer_eq_centralizer]
    exact Set.isClosed_centralizer {b}
  have : T2Space Q := leftQuotient_t2Space _ hc
  have : SecondCountableTopology Q := TopologicalSpace.Quotient.secondCountableTopology
    (leftQuotient_isOpenQuotientMap (glCentralizer b)).isOpenMap
  have := leftQuotient_locallyCompactSpace (glCentralizer b)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

omit [NeZero n] in
theorem proper_linearOrbit (hx : IsRegularSemisimple (x ^ n)) :
    IsProperMap (linearOrbit x v) ∧ IsProperMap (fun q => linearOrbit x v q ^ n) := by
  have : T2Space F := inferInstanceAs (T2Space v.Completion)
  obtain ⟨hl,hs⟩ := linearPlace_topology v
  apply proper_orbit_pair
  rw [← map_pow]
  exact isRegularSemisimple_baseChange hx

/-- Conjugate the ordinary root first and take its corrected power upstairs. -/
def starOrbit (a : rootsOfUnity n K) (q : Q) : E :=
  inl σ (kpTraceDeterminantCorrection hζ c x w) *
    (inl σ a * kpNthPowerLift σ n (linearOrbit x v q))

theorem starOrbit_right (a : rootsOfUnity n K) (q : Q) :
    (starOrbit C x v a q).right = (linearOrbit x v q) ^ n := by
  change projection σ (starOrbit C x v a q) = _
  simp [starOrbit]
  exact projection_kpNthPowerLift σ n (linearOrbit x v q)

theorem starOrbit_out (a : rootsOfUnity n K) (q : Q) :
    starOrbit C x v a q = (sectionMap σ (Quotient.out q))⁻¹ * kpTraceStarCoordinate C x w a *
      sectionMap σ (Quotient.out q) := by
  let z := sectionMap σ (Quotient.out q)
  have hz := kpNthPowerLift_conj σ (n := n) (fun t => Subtype.ext t.property) z⁻¹ b
  rw [map_inv, inv_inv, inv_inv] at hz
  have hq : (projection σ z)⁻¹ * b * projection σ z = linearOrbit x v q :=
    congrArg (linearOrbit x v) (Quotient.out_eq q)
  rw [hq] at hz
  have hc (t : rootsOfUnity n K) : Commute z⁻¹ (inl σ t) :=
    Subgroup.mem_center_iff.mp ((σ).inl_mem_center t) _
  rw [starOrbit, kpTraceStarCoordinate, kpTraceLocalPower, hz, ← mul_assoc z⁻¹ (inl σ _),
    (hc _).eq, mul_assoc (inl σ _) z⁻¹, ← mul_assoc z⁻¹ (inl σ a), (hc a).eq]
  simp [mul_assoc, z]

theorem continuous_starOrbit (a : rootsOfUnity n K) (hx : IsRegularSemisimple (x ^ n)) :
    letI := C.topology w
    Continuous (starOrbit C x v a) := by
  let := C.topology w
  have := C.group w
  have hp := C.proj w
  have hc : Continuous (kpNthPowerLift σ n) := by
    apply (hp.isOpenMap.isQuotientMap hp.continuous
      (NormalizedTwoCocycle.Extension.projection_surjective σ)).continuous_iff.mpr
    rw [show kpNthPowerLift σ n ∘ projection σ = fun y : E => y ^ n from
      funext fun y => (pow_eq_kpNthPowerLift σ (n := n) (fun t => Subtype.ext t.property) y).symm]
    exact continuous_id.pow n
  exact continuous_const.mul (continuous_const.mul (hc.comp (proper_linearOrbit x v hx).1.continuous))

end Langlands.KazhdanPatterson.KPArchRadial
