import Langlands.Stabilization.Geometric.RegularPlaceTransport

/-! Intrinsic integrals on the projected regular classes. -/

noncomputable section
open Langlands.Global Langlands.TraceFormula Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical CategoryTheory.MonObj

universe u w w'
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests OrbitalLift Ordinary.RationalTest RegularOrbit StableShift LeviMeasuredPlaces
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact
  partTopology pointSigma pointSigma_borel orbitMeasurableSpace orbitBorelSpace

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {K : ArchCompact W V} (P : HaarFamily W V)

/-- The local normalizations exist on each projected ordinary class. -/
def RegularImages (ζ : W.Character) : Prop :=
  ∀ (i : V) (r : StableProjection ζ V i) (a : ↥r.val),
    ∀ p ∈ a.val, ∃ m : QuotientMeasure p.2, P.LocalAt i p.1 m

variable {T : GeometricTests ζ V} {B : DistributionBasis ζ V T}

theorem regularImages (N : B.RegularNormalization) (hw : P.OnLifts N) :
    P.RegularImages ζ := by
  rintro i ⟨r,δ,rfl⟩ ⟨a,ha⟩ p hp
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨x,hx,rfl⟩ := hp
  let y : W.domain V x.1 := ⟨x.2,in_domain hx⟩
  obtain ⟨n,hn⟩ := (N.lifts δ).move_offset T ⟨c,hc⟩ (y := y) hx
  exact P.exists_local (P.moved T (hw δ ⟨c,hc⟩) hn) i

variable {P} (hP : P.RegularImages ζ) (i : V) (r : StableProjection ζ V i)

private theorem inhabited_class (a : ↥r.val) : a.val.Nonempty := by
  obtain ⟨r,δ,rfl⟩ := r
  obtain ⟨a,ha⟩ := a
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨_,j,x,_,he,_⟩ := c.property
  have hx : (⟨j,x.val⟩ : M.Points V) ∈ c.val := by rw [he]; exact W.mem_orbit _ _ _
  exact ⟨_,_,hx,rfl⟩

/-- One normalized orbital integral for an ordinary projection. -/
def ordinaryValue (hP : P.RegularImages ζ) (i : V) (r : StableProjection ζ V i)
    (a : ↥r.val) (f : (M.localGroup i.val).toMultipleGroup.points → ℂ) : ℂ :=
  let ha := inhabited_class i r a
  summand i ζ ha.some (hP i r a _ ha.some_mem).choose f

/-- Sum over distinct ordinary projections, without any local indexing system. -/
def projectionIntegral (hP : P.RegularImages ζ) (i : V) (r : StableProjection ζ V i)
    (f : (M.localGroup i.val).toMultipleGroup.points → ℂ) : ℂ :=
  ∑ a : ↥r.val, ordinaryValue hP i r a f

variable (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)

include hV in
theorem ordinaryValue_eq (a : ↥r.val) {p : (M.localGroup i.val).toMultipleGroup.points}
    (hp : p ∈ a.val) {m : QuotientMeasure p.2} (hm : P.LocalAt i p.1 m)
    {f : (M.localGroup i.val).toMultipleGroup.points → ℂ} (hf : HeckeFactor ζ K i f) :
    ordinaryValue hP i r a f = summand i ζ p m f := by
  let u := inhabited_class i r a
  obtain ⟨δ,hδ⟩ := r.property
  change RegularOrbit.factors δ i = r.val at hδ
  have ha : a.val ∈ RegularOrbit.factors δ i := hδ.symm ▸ a.property
  obtain ⟨c,hc,he⟩ := Finset.mem_image.mp ha
  apply P.summand_eq i hm (hP i r a _ u.some_mem).choose_spec _ _ hf
  · rw [← he] at hp
    obtain ⟨x,hx,rfl⟩ := hp
    rw [← projection_eq hV i hx,he]
    exact u.some_mem
  · have hu : u.some ∈ projection i c := by rw [he]; exact u.some_mem
    obtain ⟨x,hx,hx'⟩ := hu
    rw [← hx']
    exact free_at (δ.regular c hc x hx) i

variable {D : LeviMeasuredPlaces.{u,w} ζ K} (h : D.CoversRegular)

include hP in
theorem reference_at (a : ↥r.val) (q : (D.places.tests i).Index)
    (hq : (⟨(D.argument i q).j,(D.argument i q).y⟩ :
      (M.localGroup i.val).toMultipleGroup.points) ∈ a.val) :
    P.LocalAt i (D.argument i q).j (P.reference D i q) := by
  have he : ∃ n : QuotientMeasure (D.argument i q).y, P.LocalAt i (D.argument i q).j n :=
    hP i r a _ hq
  rw [reference,dite_eq_left he]
  exact he.choose_spec

include hV in
theorem projectionIntegral_eq (f : (D.places.tests i).Test) :
    projectionIntegral hP i r (D.places.embed i f) = (P.projectionTests h i).orbital r f := by
  obtain ⟨r,δ,rfl⟩ := r
  change _ = actRows (P.projectionRows h i) (fun q => (D.places.tests i).orbital q f)
    (componentsOf δ i)
  rw [actRows_apply, P.projectionRows_eq]
  unfold projectionIntegral localSum regularRows FactorChoice.row
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finsupp.linearCombination_single, smul_eq_mul]
  let A := localChoices h δ
  let q := A.index i a
  refine Eq.trans ?_ (P.summand_weight i D q f).symm
  exact ordinaryValue_eq hP i (componentsOf δ i) hV a (A.mem i a)
    (reference_at hP i (componentsOf δ i) a q (A.mem i a)) (D.places.heckeFactor i f)

include hV hP in
theorem projectionClass_iff (f g : (D.places.tests i).Test) :
    (P.projectionTests h i).classOf f = (P.projectionTests h i).classOf g ↔
      ∀ a : StableProjection ζ V i,
        projectionIntegral hP i a (D.places.embed i f) =
        projectionIntegral hP i a (D.places.embed i g) := by
  rw [(P.projectionTests h i).classOf_eq_iff]
  exact forall_congr' fun a => by rw [projectionIntegral_eq hP i a hV h,
    projectionIntegral_eq hP i a hV h]

variable {E : LeviMeasuredPlaces.{u,w'} ζ K} (h' : E.CoversRegular)

include hV hP in
theorem projection_same (f : (D.places.tests i).Test) :
    (P.projectionTests h' i).orbital r (D.sameTests E i f) =
      (P.projectionTests h i).orbital r f := by
  rw [← projectionIntegral_eq hP i r hV h', ← projectionIntegral_eq hP i r hV h,
    embed_same]

end Langlands.Stabilization.Geometric.HaarFamily
