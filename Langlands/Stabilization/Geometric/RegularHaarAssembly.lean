import Langlands.Stabilization.Geometric.RegularHaarTransport

/-! Coherent regular lifts with product measures on the central height domain. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.TraceFormula Langlands.QuotientIntegration MeasureTheory
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.HaarFamily
open OrbitalLift GeometricTests Ordinary.RationalTest RegularOrbit StableShift
open Langlands.Stabilization.Geometric.Descent
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable
  pointSigma pointSigma_borel orbitMeasurableSpace orbitBorelSpace orbitSnd orbitLC orbitT2

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {P : HaarFamily W V} (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {j : M.Indices V} {x : W.domain V j}

set_option maxHeartbeats 700000 in
theorem at_iff (m : QuotientMeasure x) (n : ∀ i : V, QuotientMeasure (x.val i))
    (hn : ∀ i, P.LocalAt i (j i) (n i)) :
    P.At m ↔ m.ν = (productMeasure hV x n).ν := by
  constructor
  · exact fun hm => ((weilNormalized_iff hV m n).mp (P.normalized hV hm n hn)).2
  intro he
  unfold LocalAt at hn
  choose vol hvol hr hi hw using hn
  let R : WeilData x.val n :=
    ⟨fun i => P.ambient i (j i),vol,fun i => P.haar i (j i),fun i => P.right i (j i),hvol,hr,hw⟩
  let e := centralQuotient (W.domain V j) (closed_domain W V j) (W.heightCorrection hV j) x
  obtain ⟨v,hv,hvr,heq,hwq⟩ := (R.compatible_map_iff e m).mpr he
  exact ⟨v,hv,hvr,heq.trans (congrArg Measure.pi (funext hi)),hwq⟩

variable (hP : P.RegularImages ζ) (δ : ζ.RegularStableClass V)

include hP hV in
theorem measure_at (c : ↥δ.orbits) (hx : (⟨j,x.val⟩ : M.Points V) ∈ c.val.val) :
    ∃ m : QuotientMeasure x, P.At m := by
  choose n hn using fun i => hP i (componentsOf δ i) (project δ c i) (atPlace i ⟨j,x.val⟩)
    ⟨_,hx,rfl⟩
  exact ⟨productMeasure hV x n,(at_iff hV _ n hn).mpr rfl⟩

include hV in
theorem At.unique {m m' : QuotientMeasure x} (hm : P.At m) (hm' : P.At m') : m = m' := by
  choose n hn using P.exists_local hm
  have e := ((at_iff hV m n hn).mp hm).trans ((at_iff hV m' n hn).mp hm').symm
  cases m
  cases m'
  congr

theorem point_at_offset (z : W.Points V) (c : ↥δ.orbits) :
    ∃ y : M.Points V, y ∈ c.val.val ∧ offsets W y = z := by
  obtain ⟨_,k,a,_,ha,_⟩ := c.val.property
  let u := z * (offsets W ⟨k,a.val⟩)⁻¹
  let y : M.Points V := ⟨k,W.embedAt V k u * MulAut.conj (1 : M.ComponentPoints V k) a.val⟩
  have hy : y ∈ c.val.val := by
    rw [ha]
    exact ⟨u,1,rfl⟩
  refine ⟨y,hy,?_⟩
  rw [offsets_translate (x := ⟨k,a.val⟩) u 1 (δ.regular c.val c.property y hy) rfl]
  exact inv_mul_cancel_right _ _

theorem stable_at_offset (c d : ↥δ.orbits) {a b : M.Points V}
    (ha : a ∈ c.val.val) (hb : b ∈ d.val.val) (he : offsets W a = offsets W b) (i : V) :
    GeometricAt (M := M) i (atPlace i a) (atPlace i b) := by
  obtain ⟨z,hz⟩ := δ.related c.val c.property a ha d.val d.property b hb i
  have hr : Rel (W.localTorus i.val) z (atPlace i a) (atPlace i b) := hz
  have eq := hr.offset_eq (free_at (δ.regular c.val c.property a ha) i)
  change offsets W a i = z * offsets W b i at eq
  rw [he] at eq
  have h1 : z = 1 := mul_right_cancel (eq.symm.trans (one_mul _).symm)
  subst z
  rw [map_one,one_mul] at hz
  exact hz

include hP hV in
/-- The representatives can be chosen with any common offset, using the same
local ambient and centralizer measures throughout. -/
theorem regularLifts (z : W.Points V) :
    ∃ L : DistributionBasis.RegularLifts δ, L.centralOffset = z ∧ ∀ c, P.At (L.measure c) := by
  choose y hy hz using point_at_offset δ z
  let a (c : ↥δ.orbits) : W.domain V (y c).1 := ⟨(y c).2,in_domain (hy c)⟩
  choose m hm using fun c => measure_at hV hP δ c (x := a c) (hy c)
  let L : DistributionBasis.RegularLifts δ := {
    component := fun c => (y c).1
    point := a
    represents := fun c => W.orbit_eq_of_point (hy c)
    stable := fun c d => stable_at_offset δ c d (hy c) (hy d) ((hz c).trans (hz d).symm)
    measure := m }
  obtain ⟨c,hc⟩ := δ.nonempty
  exact ⟨L,(L.centralOffset_eq ⟨c,hc⟩).symm.trans (hz _),hm⟩

/-- Select a coherent family of product-normalized representatives at the
specified common offset. The individual representatives need not be unique. -/
def liftsAt (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (hP : P.RegularImages ζ)
    (δ : ζ.RegularStableClass V) (z : W.Points V) : DistributionBasis.RegularLifts δ :=
  (regularLifts hV hP δ z).choose

theorem liftsAt_offset (z : W.Points V) : (liftsAt hV hP δ z).centralOffset = z :=
  (regularLifts hV hP δ z).choose_spec.1

theorem liftsAt_normalized (z : W.Points V) (c : ↥δ.orbits) :
    P.At ((liftsAt hV hP δ z).measure c) :=
  (regularLifts hV hP δ z).choose_spec.2 c

theorem exists_regularLifts (W : GlobalCentralTorus M) (V : Finset (Place F))
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) :
    ∃ P : HaarFamily W V, P.Complete ∧ ∀ (ζ : W.Character) (δ : ζ.RegularStableClass V)
      (z : W.Points V), ∃ L : DistributionBasis.RegularLifts δ,
        L.centralOffset = z ∧ ∀ c, P.At (L.measure c) := by
  obtain ⟨P,hP⟩ := nonempty_complete W V
  exact ⟨P,hP,fun ζ => regularLifts hV (hP.regularImages ζ)⟩

variable {δ} {T : GeometricTests ζ V} {B : DistributionBasis ζ V T}

theorem ratio_at_offset {L L' : DistributionBasis.RegularLifts δ}
    (c : ↥δ.orbits) (hl : P.At (L.measure c)) (hl' : P.At (L'.measure c))
    {a : ℂˣ} (ha : B.OrbitalRatio c.val (L.measure c) a) :
    B.OrbitalRatio c.val (L'.measure c)
      ((ζ.onPlaces V (L.centralOffset⁻¹ * L'.centralOffset))⁻¹ * a) := by
  have hx : (⟨L'.component c,(L'.point c).val⟩ : M.Points V) ∈ c.val.val := by
    rw [← L'.represents]
    exact W.mem_orbit _ _ _
  obtain ⟨m,hm⟩ := L.move_offset T c (y := L'.point c) hx
  rw [L'.centralOffset_eq c] at hm
  obtain rfl := At.unique T.arch (P.moved T hl hm) hl'
  exact ha.moved hm

theorem liftsAt_ratio (z t : W.Points V) (c : ↥δ.orbits) {a : ℂˣ}
    (ha : B.OrbitalRatio c.val ((liftsAt hV hP δ z).measure c) a) :
    B.OrbitalRatio c.val ((liftsAt hV hP δ t).measure c)
      ((ζ.onPlaces V (z⁻¹ * t))⁻¹ * a) := by
  have hr := ratio_at_offset c (liftsAt_normalized hV hP δ z c)
    (liftsAt_normalized hV hP δ t c) ha
  rwa [liftsAt_offset,liftsAt_offset] at hr

end Langlands.Stabilization.Geometric.HaarFamily
