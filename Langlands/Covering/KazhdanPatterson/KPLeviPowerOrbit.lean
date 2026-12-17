import Langlands.Covering.KazhdanPatterson.KPRestrictedOrbitalInterpolation
import Mathlib.Topology.LocalAtTarget

/-! # The rational power orbits in an adelic Levi preimage -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.Topology Global TraceFormula QuotientIntegration BaseChange
open Covering.CentralCover
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl inl_injective)
open scoped Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {r n : ℕ} {c : ℤ} {ι : Type*}
  (B : BlockShape r)
local notation "M" => B.leviSubgroup (Adeles K)
local notation "L" => B.leviEmbedding K
local notation "U" => B.leviEmbedding (Adeles K)

private theorem rational_block (x : B.Levi K) :
    AdelicGL.rational K r (L x) = U (fun i => AdelicGL.rational K (B.size i) (x i)) := by
  apply Units.ext
  ext a b
  obtain ⟨⟨i, u⟩, rfl⟩ := B.indexEquiv.surjective a
  obtain ⟨⟨j, v⟩, rfl⟩ := B.indexEquiv.surjective b
  change (AdelicGL.rational K r (L x)).val (B.index i u) (B.index j v) =
    (U (fun k => AdelicGL.rational K (B.size k) (x k))).val (B.index i u) (B.index j v)
  by_cases h : i = j
  · subst j
    rw [AdelicGL.rational_apply, B.leviEmbedding_apply_same, B.leviEmbedding_apply_same,
      AdelicGL.rational_apply]
  · rw [AdelicGL.rational_apply, B.leviEmbedding_apply_ne _ _ u v h,
      B.leviEmbedding_apply_ne _ _ u v h, map_zero]

/-- Adelic conjugacy with a conjugator in the Levi detects rational Levi classes. -/
theorem KPLeviClass.eq_of_adelicLeviConj {x y : B.Levi K} (g : M)
    (h : g.val * AdelicGL.rational K r (L x) * g.val⁻¹ = AdelicGL.rational K r (L y)) :
    KPLeviClass.mk B x = KPLeviClass.mk B y := by
  obtain ⟨z, hz⟩ := g.property
  rw [← hz, rational_block, rational_block, ← map_inv, ← map_mul, ← map_mul] at h
  have he := B.leviEmbedding_injective (Adeles K) h
  exact funext fun i => ConjClasses.mk_eq_mk_iff_isConj.mpr
    ((kp_isConj_rational_iff (x i) (y i)).mp (isConj_iff.mpr ⟨z i, congrFun he i⟩))

namespace KPTraceCoverData
variable [NeZero n] {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ r c)
local notation "E" => C.datum.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "κ" => inl C.datum.cocycle
local notation "π" => kpCoverProjection C.datum

/-- Preimage of the adelic Levi in the global cover. -/
abbrev adelicLeviPreimage : Subgroup E := (M).comap P
local notation "V" => C.adelicLeviPreimage B

/-- Projection of the covered Levi. -/
def adelicLeviProjection : V →* M :=
  ((P).comp (V).subtype).codRestrict M (fun x => x.property)

/-- Inclusion of the coefficient group into the covered Levi. -/
def adelicLeviInl : rootsOfUnity n K →* V :=
  (κ).codRestrict V fun a => by
    change P (κ a) ∈ M
    rw [kpNumberFieldAdelicProjection_inl]
    exact (M).one_mem

/-- The rational section restricted to block diagonal matrices. -/
def leviRationalLift : B.Levi K →* V :=
  (C.rationalLift.comp L).codRestrict V fun x => by
    change P (C.rationalLift (L x)) ∈ M
    rw [WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
      C.s C.hs C.hcoeff C.hTor, rational_block]
    exact ⟨_, rfl⟩

local notation "R" => C.leviRationalLift B
local notation "q" => C.adelicLeviProjection B
local notation "kL" => C.adelicLeviInl B

theorem project_leviRationalLift (x : B.Levi K) :
    (q (R x)).val = AdelicGL.rational K r (L x) :=
  WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor _

/-- The good rational powers in any Levi form a locally finite separated family. -/
theorem leviPowerOrbitFamily (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (x : ι → B.Levi K) (hx : Function.Injective fun i => KPLeviClass.mk B (x i ^ n)) :
    letI := C.topology
    letI := C.datum.adelicTopology
    KPGenuineOrbitFamily q kL (fun i => R (x i ^ n)) := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  refine ⟨fun _ _ h => inl_injective _ (congrArg Subtype.val h),
    fun a => Subtype.ext (kpNumberFieldAdelicProjection_inl _ a), ?_, ?_, ?_⟩
  · intro i y h
    apply Subtype.ext
    exact (C.goodLevi_iff_pow B hr h1 _).mpr ⟨x i, rfl⟩ y.val y.property
      (h.map (M).subtype)
  · intro i j h
    obtain ⟨g,hg⟩ := isConj_iff.mp h
    have he := congrArg (M).subtype hg
    rw [map_mul, map_mul, map_inv, Subgroup.subtype_apply, Subgroup.subtype_apply,
      Subgroup.subtype_apply, project_leviRationalLift, project_leviRationalLift] at he
    exact hx (KPLeviClass.eq_of_adelicLeviConj B g he)
  · intro Ω hΩ
    have hc := kpNumberFieldAdelicProjection_continuous C.datum C.levels C.proj
    have hfin := KPLeviClass.finite_ambientSupport B (hΩ.image
      (hc.comp (continuous_subtype_val : Continuous ((V).subtype))))
    apply (hfin.preimage hx.injOn).subset
    rintro i ⟨g, hg, hconj⟩
    have he := (M).subtype.map_isConj hconj
    rw [Subgroup.subtype_apply, project_leviRationalLift] at he
    obtain ⟨z, hz⟩ := isConj_iff.mp he
    refine ⟨x i ^ n, rfl, (M).subtype (q g), ⟨g, hg, rfl⟩, ?_⟩
    rw [← hz]
    simpa only [inv_inv] using charpoly_conj z⁻¹ (AdelicGL.rational K r (L (x i ^ n)))

/-- Interpolate rational power orbital integrals on a covered Levi by restricting
smooth anti-genuine tests on the entire adelic cover. -/
theorem interpolate_leviPowerOrbitalIntegrals (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (x : ι → B.Levi K) (hx : Function.Injective fun i => KPLeviClass.mk B (x i ^ n)) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace V := borel V
    ∀ (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id V) (R (x i ^ n))))),
      (∀ i, ν i ≠ 0) →
      (∀ i, IsFiniteMeasureOnCompacts ((ν i).map
        (twistedOrbitFunction (MonoidHom.id V) (R (x i ^ n)) id))) →
      ∀ w : ι →₀ ℂ, ∃ f : E → ℂ, kpTraceAntiGenuine κ C.ε f ∧ IsCoverTestFunction π f ∧
        ∀ i, orbitalIntegral (R (x i ^ n)) (ν i) (f ∘ (V).subtype) = w i := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let : MeasurableSpace V := borel V
  have : BorelSpace V := ⟨rfl⟩
  intro ν hn hf w
  have hp := kpNumberFieldAdelicProjection_continuous C.datum C.levels C.proj
  have ho := kpNumberFieldAdelicProjection_isOpenMap C.datum C.levels C.proj
  have hu := kpNumberFieldAdelicProjection_surjective C.datum
  have := adeles_t2Space K
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ht, hl, hsc, -⟩ := C.tensorTopology (by omega)
  have hc : IsClosed (V : Set E) := (B.isClosed_leviSubgroup (Adeles K)).preimage hp
  have : LocallyCompactSpace V := hc.locallyCompactSpace
  have : SecondCountableTopology V := hc.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have hq : IsQuotientMap q := by
    apply (ho.restrictPreimage (M : Set (AdelicGL K r))).isQuotientMap hp.restrictPreimage
    intro z
    obtain ⟨y, hy⟩ := hu z.val
    exact ⟨⟨y, show P y ∈ M from hy.symm ▸ z.property⟩, Subtype.ext hy⟩
  have hk (z w : E) (he : P z = P w) : ∃ a, z = κ a * w := by
    have he' := (kpNumberFieldAdelicProjection_eq_one_iff C.datum (z * w⁻¹)).mp
      (by rw [map_mul, map_inv, he, mul_inv_cancel])
    exact ⟨_, mul_inv_eq_iff_eq_mul.mp he'⟩
  have cov := isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
  have hs := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r) (CommRingCat.of K)
  have : AlgebraicGeometry.Smooth (kpLinearScheme K r).X.hom :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth (n := Nat.card (Fin r × Fin r))
      (f := (kpLinearScheme K r).X.hom)
  have : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K r).X.hom := inferInstance
  exact (C.leviPowerOrbitFamily B hr h1 x hx).interpolate_restriction
    (j := (V).subtype) (i := (M).subtype) C.ε cov hs (ho.isQuotientMap hp hu)
    (inl_injective _) hk (kpNumberFieldAdelicProjection_inl _) hq
    hc.isClosedEmbedding_subtypeVal continuous_subtype_val Subtype.val_injective
    (fun _ => rfl) (fun _ => rfl) hn hf w

end KPTraceCoverData
end Langlands.KazhdanPatterson
