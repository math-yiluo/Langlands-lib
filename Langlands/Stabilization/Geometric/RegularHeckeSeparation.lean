import Langlands.Stabilization.Geometric.HeckeCentralAverage
import Langlands.Stabilization.Geometric.RegularHeckeInterpolation
import Mathlib.MeasureTheory.Measure.Support

/-! Separation of regular orbital integrals with specified central character. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration
open Filter Topology MeasureTheory MeasureTheory.Measure Set
open scoped Classical CategoryTheory.MonObj Pointwise

universe u
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift Ordinary.RationalTest
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology domainTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable
  orbitMeasurableSpace orbitBorelSpace orbitT2 orbitLC orbitSnd Descent.CentralPeriod.localTopology
  CentralAverage.group CentralAverage.t2 CentralAverage.lc CentralAverage.countable
  CentralAverage.measurable CentralAverage.borelSpace

/-- Every nonempty open set of the centralizer quotient has positive mass. -/
theorem OrbitalLift.QuotientMeasure.openPos {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    {x : H} (m : QuotientMeasure x) : m.ν.IsOpenPosMeasure := by
  constructor
  rintro U hu ⟨q,hq⟩
  obtain ⟨p,hp⟩ := Measure.nonempty_support m.nonzero
  induction p using Quotient.inductionOn with
  | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
      let g := a⁻¹ * b
      let τ := Langlands.Induction.quotientRight (twistedCentralizer (MonoidHom.id _) x) g
      have hc : Continuous τ := (continuous_id.mul_const g).quotient_map' _
      have he : τ (Quotient.mk _ a) = Quotient.mk _ b := by
        change Quotient.mk _ (a * (a⁻¹ * b)) = _
        rw [mul_inv_cancel_left]
      have hv : τ ⁻¹' U ∈ 𝓝 (Quotient.mk _ a) :=
        (hu.preimage hc).mem_nhds (show τ (Quotient.mk _ a) ∈ U by rwa [he])
      have hpos := (Measure.mem_support_iff_forall _).mp hp _ hv
      rw [(m.invariant g).measure_preimage hu.measurableSet.nullMeasurableSet] at hpos
      exact hpos.ne'

namespace RegularArgument
variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {j : M.Indices V}
    (a : RegularArgument W V j) (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (ha : W.RegularModTorus (⟨j,a.point.val⟩ : M.Points V))
    (ζ : W.Character)

/-- All central translates of the ordinary orbit, in the height domain. -/
def centralRange : Set (W.Domain V) := Set.range fun p => (⟨j,centralOrbit a.point p⟩ : W.Domain V)

theorem mem_centralRange : (⟨j,a.point⟩ : W.Domain V) ∈ a.centralRange := by
  refine ⟨(1,Quotient.mk _ 1),?_⟩
  change (⟨j,CentralAverage.incl W V j 1 * ((1 : W.domain V j)⁻¹ * a.point * 1)⟩ : W.Domain V) = _
  simp

theorem image_centralRange : forgetHeight W V '' a.centralRange = W.orbit (W.domain V) j a.point.val := by
  rw [centralRange,← Set.range_comp]
  exact centralOrbit_range a.point

include hV ha in
theorem closed_centralRange : IsClosed a.centralRange :=
  (show IsClosedEmbedding (fun p => (⟨j,centralOrbit a.point p⟩ : W.Domain V)) from
    IsClosedEmbedding.sigmaMk.comp (centralOrbit_closedEmbedding hV ha)).isClosed_range

include hV ha in
theorem positive_neighbourhood : ∃ U ∈ 𝓝 (⟨j,a.point⟩ : W.Domain V),
    ∀ p : W.Points V × OrbitSpace a.point, (⟨j,centralOrbit a.point p⟩ : W.Domain V) ∈ U →
      0 < (ζ.onPlaces V p.1 : ℂ).re := by
  let r (p : W.Points V × OrbitSpace a.point) := (⟨j,centralOrbit a.point p⟩ : W.Domain V)
  have hr : IsClosedEmbedding r := IsClosedEmbedding.sigmaMk.comp (centralOrbit_closedEmbedding hV ha)
  let D : Set (W.Points V × OrbitSpace a.point) := {p | (ζ.onPlaces V p.1 : ℂ).re ≤ 0}
  have hd : IsClosed D := isClosed_le
    (Complex.continuous_re.comp ((CentralAverage.continuous_character ζ V).comp continuous_fst)) continuous_const
  have he : r (1,Quotient.mk _ 1) = ⟨j,a.point⟩ := by
    change (⟨j,CentralAverage.incl W V j 1 * ((1 : W.domain V j)⁻¹ * a.point * 1)⟩ : W.Domain V) = _
    simp
  refine ⟨(r '' D)ᶜ,(hr.isClosedMap D hd).isOpen_compl.mem_nhds ?_,?_⟩
  · rintro ⟨p,hp,ep⟩
    obtain rfl := hr.injective (ep.trans he.symm)
    norm_num [D] at hp
  · exact fun p hp => lt_of_not_ge fun hn => hp ⟨p,hn,rfl⟩

include hV ha in
theorem positive_average (ν : Measure (W.Points V)) [ν.IsHaarMeasure] {U : Set (W.Domain V)}
    (b : SmoothCutoff (⟨j,a.point⟩ : W.Domain V) U)
    (hU : ∀ p : W.Points V × OrbitSpace a.point, (⟨j,centralOrbit a.point p⟩ : W.Domain V) ∈ U →
      0 < (ζ.onPlaces V p.1 : ℂ).re) :
    0 < (a.eval (CentralAverage.average ζ ν (fun y => (b.weight y : ℂ)))).re := by
  have : IsFiniteMeasureOnCompacts a.measure.ν := a.measure.regular.toIsFiniteMeasureOnCompacts
  have : IsOpenPosMeasure a.measure.ν := a.measure.openPos
  let r (p : W.Points V × OrbitSpace a.point) := (⟨j,centralOrbit a.point p⟩ : W.Domain V)
  have hr : IsClosedEmbedding r := IsClosedEmbedding.sigmaMk.comp (centralOrbit_closedEmbedding hV ha)
  let g (p : W.Points V × OrbitSpace a.point) := (ζ.onPlaces V p.1 : ℂ) * b.weight (r p)
  have hc : Continuous g := by
    have h : Continuous (fun x : W.domain V j => (b.weight ⟨j,x⟩ : ℂ)) :=
      continuous_iff_continuousAt.mpr (b.smooth.continuousAt j)
    exact ((CentralAverage.continuous_character ζ V).comp continuous_fst).mul
      (h.comp (centralOrbit_closedEmbedding hV ha).continuous)
  have hg : HasCompactSupport g := by
    refine (hr.isCompact_preimage b.compact).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal ?_ ((isClosed_tsupport _).preimage hr.continuous))
    intro p hp
    exact subset_closure (show b.weight (r p) ≠ 0 from fun h => hp (by simp [g,h]))
  have hi : Integrable g (ν.prod a.measure.ν) := hc.integrable_of_hasCompactSupport hg
  have he : a.eval (CentralAverage.average ζ ν (fun y => (b.weight y : ℂ))) =
      ∫ p, g p ∂ν.prod a.measure.ν := by
    rw [integral_prod_symm g hi]
    unfold eval orbitalIntegral twistedOrbitalIntegral
    apply integral_congr_ae
    filter_upwards with q
    exact Quotient.inductionOn q fun _ => rfl
  rw [he]
  change 0 < RCLike.re (∫ p, g p ∂ν.prod a.measure.ν)
  rw [← integral_re hi]
  apply integral_pos_of_integrable_nonneg_nonzero (x := (1,Quotient.mk _ 1))
    (Complex.continuous_re.comp hc) hi.re
  · intro p
    change 0 ≤ (g p).re
    by_cases h : b.weight (r p) = 0
    · simp [g,h]
    · simp only [g,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      exact mul_nonneg (hU p (b.supported (subset_closure h))).le (b.nonneg _)
  · have e : r (1,Quotient.mk _ 1) = ⟨j,a.point⟩ := by
      change (⟨j,CentralAverage.incl W V j 1 * ((1 : W.domain V j)⁻¹ * a.point * 1)⟩ : W.Domain V) = _
      simp
    simp [g,e,b.at_point]

theorem average_zero (ν : Measure (W.Points V)) {f : W.Domain V → ℂ}
    (h : ∀ y ∈ a.centralRange, f y = 0) : a.eval (CentralAverage.average ζ ν f) = 0 := by
  unfold eval orbitalIntegral twistedOrbitalIntegral
  apply integral_eq_zero_of_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h t =>
    apply integral_eq_zero_of_ae
    filter_upwards with z
    exact mul_eq_zero_of_right _ (h _ ⟨(z,Quotient.mk _ t),rfl⟩)

include hV in
/-- Isolation of one regular orbital value in any finite list whose other
central orbits omit its representative. -/
theorem separate (hz : ∀ j z, W.embedAt V j z ∈ W.domain V j) (K : ArchCompact W V)
    {I : Type*} [Finite I] (c : I → M.Indices V) (d : ∀ i, RegularArgument W V (c i))
    (hr : ∀ i, W.RegularModTorus (⟨c i,(d i).point.val⟩ : M.Points V))
    (i : I) (hi : ∀ k, k ≠ i →
      (⟨c i,(d i).point.val⟩ : M.Points V) ∉ W.orbit (W.domain V) (c k) (d k).point.val) :
    ∃ f : (hecke ζ V hV hz K).space, 0 < ((d i).eval f.val).re ∧
      ∀ k, k ≠ i → (d k).eval f.val = 0 := by
  let p : W.Domain V := ⟨c i,(d i).point⟩
  let D := ⋃ k : {k // k ≠ i}, (d k.val).centralRange
  have hd : IsClosed D := isClosed_iUnion_of_finite fun k =>
    (d k.val).closed_centralRange hV (hr k.val)
  have hp : p ∈ Dᶜ := by
    intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    apply hi k.val k.property
    rw [← (d k.val).image_centralRange]
    exact ⟨p,hk,rfl⟩
  obtain ⟨U,hu,hu'⟩ := (d i).positive_neighbourhood hV (hr i) ζ
  obtain ⟨b⟩ := SmoothCutoff.nonempty (inter_mem hu (hd.isOpen_compl.mem_nhds hp))
  let g (y : W.Domain V) := (b.weight y : ℂ)
  have hg : HasCompactSupport g := by
    apply b.compact.of_isClosed_subset (isClosed_tsupport _)
    exact closure_mono fun y (hy : g y ≠ 0) => show b.weight y ≠ 0 from
      fun h => hy (by simp [g,h])
  let ν := (Measure.haar : Measure (W.Points V))
  obtain ⟨f,hf⟩ := K.interpolate_family hV (CentralAverage.smooth ζ ν b.smooth hg)
    (CentralAverage.support ζ ν hg) hz (CentralAverage.equivariant ζ ν g) c d
  refine ⟨f,?_,?_⟩
  · rw [hf i]
    exact (d i).positive_average hV (hr i) ζ ν b (fun t ht => hu' t ht.1)
  · intro k hk
    rw [hf k]
    apply (d k).average_zero ζ ν
    intro y hy
    have h : b.weight y = 0 := by
      by_contra hn
      exact (b.supported (subset_closure hn)).2
        (mem_iUnion.mpr ⟨⟨k,hk⟩,hy⟩)
    simp only [h,Complex.ofReal_zero]

include hV in
/-- Distinct central orbits of points regular modulo the torus give
independent orbital forms on the Hecke space for any choice of volumes. -/
theorem independent (hz : ∀ j z, W.embedAt V j z ∈ W.domain V j) (K : ArchCompact W V)
    {I : Type*} (c : I → M.Indices V) (d : ∀ i, RegularArgument W V (c i))
    (hr : ∀ i, W.RegularModTorus (⟨c i,(d i).point.val⟩ : M.Points V))
    (hd : ∀ i k, k ≠ i →
      (⟨c i,(d i).point.val⟩ : M.Points V) ∉ W.orbit (W.domain V) (c k) (d k).point.val) :
    LinearIndependent ℂ (fun i => heckeIntegral hV ζ hz K (d i).regular (d i).measure) := by
  apply linearIndependent_iff'.mpr
  intro s t ht i hi
  obtain ⟨f,hf,hg⟩ := separate (hV := hV) (ζ := ζ) hz K (fun k : s => c k.val)
    (fun k => d k.val) (fun k => hr k.val) ⟨i,hi⟩ (fun k hk =>
      hd i k.val (fun he => hk (Subtype.ext he)))
  have he : ∑ k ∈ s, t k * (d k).eval f.val = 0 := by
    have e := LinearMap.congr_fun ht f
    rw [LinearMap.sum_apply] at e
    exact e
  rw [Finset.sum_eq_single_of_mem i hi (fun k hk hki => by
    rw [hg ⟨k,hk⟩ (fun h => hki (congrArg Subtype.val h)),mul_zero])] at he
  refine (mul_eq_zero.mp he).resolve_right ?_
  intro h
  exact hf.ne (by rw [h]; rfl)

end RegularArgument
end Langlands.Stabilization.Geometric
