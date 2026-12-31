import Langlands.Representation.CuspidalInduction.AverageContraction
import Langlands.Representation.CuspidalInduction.SectionRadical
import Langlands.Representation.CuspidalInduction.SplitProjector

/-! The contracting-filter argument on p. 40. We work with the actual
Jacquet relations. A single depth section agreeing with the radical lifts
suffices to test every compact open average of invertible pro-order. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Langlands.Compact Langlands.Cohomology Filter Topology
variable {κ G E T V : Type*} [Field κ] [Group G] [TopologicalSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {q : E →* G} {K : T → Subgroup G} (j : SectionAt q K)
    [AddCommGroup V] [Module κ V] {π : Representation κ E V}

theorem SectionAt.open_range (ext : Extension q) (x : T) (ho : IsOpen (K x : Set G)) :
    IsOpen ((j.lift x).range : Set E) := by
  let _ : Finite q.ker := ext.finite
  have op : IsOpen ((K x).comap q : Set E) := ho.preimage ext.cont
  let f := j.kernelCoordinate ext x
  have hf : IsOpen (f.ker : Set ((K x).comap q)) :=
    (isOpen_discrete ({1} : Set q.ker)).preimage (j.continuous_coordinate ext x)
  have eq : Subtype.val '' (f.ker : Set ((K x).comap q)) = ((j.lift x).range : Set E) := by
    ext e
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact (j.coordinate_one a).mp ha
    · rintro h
      have he : q e ∈ K x := by
        obtain ⟨a,rfl⟩ := h
        rw [j.proj]
        exact a.property
      exact ⟨⟨e,he⟩,(j.coordinate_one ⟨e,he⟩).mpr h,rfl⟩
  rw [← eq]
  exact op.isOpenMap_subtype_val _ hf

/-- This geometric condition is expressed entirely downstairs except for the
escaping set and its compact right factor. -/
def Escape (q : E →* G) (radicals : Set (Subgroup G)) : Prop :=
  ∀ S : Set E, ¬ CompactModulo (Subgroup.center E) S →
    ∃ f : Filter (E × E), f.NeBot ∧ (∀ᶠ b in f, b.1 * b.2 ∈ S) ∧
      (∃ C : Set E, IsCompact C ∧ ∀ᶠ b in f, b.2 ∈ C) ∧
      ∃ U ∈ radicals, ∀ u ∈ U,
        Tendsto (fun b : E × E => q b.1 * u * (q b.1)⁻¹) f (𝓝 1)

omit [IsTopologicalGroup E] [T2Space E] in
theorem SectionAt.contracted {I : Type*} {f : Filter I} {a : I → E}
    (stable : ∀ g : G, ∀ t, ∃ y, MovesGroup g (K t) (K y))
    (x : T) (ho : IsOpen (K x : Set G)) {n : E} (hn : n ∈ j.image)
    (h : Tendsto (fun i => q (a i) * q n * (q (a i))⁻¹) f (𝓝 1))
    (U : OpenSubgroup E) : ∀ᶠ i in f, a i * n * (a i)⁻¹ ∈ U := by
  let S := (j.lift x) ⁻¹' (U : Set E)
  have op : IsOpen S := U.isOpen.preimage (j.cont x)
  have one : (1 : G) ∈ Subtype.val '' S :=
    ⟨1,show j.lift x 1 ∈ U from by rw [map_one]; exact U.one_mem,rfl⟩
  filter_upwards [h.eventually_mem ((ho.isOpenMap_subtype_val S op).mem_nhds one)] with i hi
  obtain ⟨b,hb,eb⟩ := hi
  have him := j.conjugate (a i) n hn (stable _)
  rw [j.unique him b (by rw [map_mul,map_mul,map_inv]; exact eb)]
  exact hb

variable {radicals : Set (Subgroup G)}
    (stable : ∀ g : G, ∀ t, ∃ y, MovesGroup g (K t) (K y))
    (x : T) (ho : IsOpen (K x : Set G))
    (esc : Escape q radicals) (smooth : IsSmooth π)
    (paired : ∀ U ∈ radicals, SectionAt.Paired K U)
    (van : ∀ U (hu : U ∈ radicals), Subsingleton (Jacquet.Coinvariants π (j.above (paired U hu))))

include stable x ho esc smooth van in
theorem support_of_escape (B : CompactOpenData κ E) (v : V) : CentralSupport B smooth v := by
  let S := Function.support (fun e => B.avg smooth (π e v))
  by_contra bad
  obtain ⟨f,ne,hs,⟨C,cp,hc⟩,U,hu,contracts⟩ := esc S bad
  let N := j.above (paired U hu)
  have small : ∀ n ∈ N, ∀ᶠ b in f, b.1 * n * b.1⁻¹ ∈ B.H :=
    fun n hn => j.contracted (a := Prod.fst) stable x ho hn.2 (contracts (q n) hn.1) B.group
  have zero := average_zero_compact B smooth N (van U hu)
    (g := Prod.fst) small (d := Prod.snd) cp hc v
  obtain ⟨b,hb,hz⟩ := (hs.and zero).exists
  exact hb hz

variable [IsTopologicalGroup G] [T2Space G] {p : ℕ}

def SectionAt.group (ext : Extension q) (x : T) (ho : IsOpen (K x : Set G))
    (pro : IsProPSubgroup p (K x)) (hp : (p : κ) ≠ 0) : CompactOpenData κ E :=
  letI := pro.compactSpace
  ⟨(j.lift x).range,j.open_range ext x ho,isCompact_range (j.cont x),
    section_proOrder pro hp (j.lift x) (j.cont x)⟩

include stable x ho esc smooth van in
theorem admissible_of_escape (ext : Extension q) (fg : ZCompact.AlmostFG (Subgroup.center G))
    (irr : π.IsIrreducible) (pro : IsProPSubgroup p (K x)) (hp : (p : κ) ≠ 0) :
    IsAdmissible π := by
  let _ := pro.compactSpace
  let _ := pro.totallyDisconnectedSpace
  apply ZCompact.isAdmissible π smooth irr _ le_rfl (almostFG_center ext fg)
  intro v U
  let L := U.toSubgroup.comap (j.lift x)
  let H := L.map (j.lift x)
  have eq : H = (j.lift x).range ⊓ U.toSubgroup := by
    ext e
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,rfl⟩,ha⟩
    · rintro ⟨⟨a,rfl⟩,ha⟩
      exact ⟨a,ha,rfl⟩
  have op : IsOpen (H : Set E) := by rw [eq]; exact (j.open_range ext x ho).inter U.isOpen
  have cp : IsCompact (H : Set E) := (isCompact_range (j.cont x)).of_isClosed_subset
    (H.isClosed_of_isOpen op) (show H ≤ (j.lift x).range from eq.le.trans inf_le_left)
  have cl : IsCompact (L : Set (K x)) :=
    (L.isClosed_of_isOpen (U.isOpen.preimage (j.cont x))).isCompact
  have hu : InvertibleProOrder κ H :=
    ((InvertibleProOrder.of_isProPSubgroup pro (isUnit_iff_ne_zero.mpr hp)).subgroup L).map
      cl (j.lift x) (j.cont x)
  let B : CompactOpenData κ E := ⟨H,op,cp,hu⟩
  refine ⟨B.group,show H ≤ U.toSubgroup from eq.le.trans inf_le_right,cp,hu,?_⟩
  exact CompactModulo.bounded (support_of_escape j stable x ho esc smooth paired van B v)

end CuspidalInduction.Cover
