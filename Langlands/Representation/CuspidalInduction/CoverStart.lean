import Langlands.Representation.CuspidalInduction.CoverMinimum

/-! Existence part of A.3 given the local splitting on conjugates from KS. -/
noncomputable section
namespace CuspidalInduction.Cover
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
variable {G E T V : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
  [AddCommGroup V] [Module κ V] [TopologicalSpace T] [MulAction G T] (D : DepthGeometry G T)
  {q : E →* G} {π : Representation κ E V}

theorem uniform (B : Subgroup G) (hB : IsOpen (B : Set G)) :
    ∃ r, ∀ x ∈ D.alcove, D.K x r ≤ B := by
  apply D.closed.induction_on (p := fun S => ∃ r, ∀ x ∈ S, D.K x r ≤ B)
  · exact ⟨0,fun _ h => h.elim⟩
  · rintro S R h ⟨r,hr⟩
    exact ⟨r,fun x hx => hr x (h hx)⟩
  · rintro S R ⟨r,hr⟩ ⟨s,hs⟩
    refine ⟨max r s,?_⟩
    rintro x (hx|hx)
    · exact (D.antitone x (le_max_left _ _)).trans (hr x hx)
    · exact (D.antitone x (le_max_right _ _)).trans (hs x hx)
  intro x _
  obtain ⟨r,_,hr⟩ := (D.basis x).mem_iff.mp (hB.mem_nhds B.one_mem)
  obtain ⟨s,hs⟩ := exists_gt r
  refine ⟨{y | D.K y s ≤ D.K x r},mem_nhdsWithin_of_mem_nhds ?_,s,fun _ hy =>
    le_trans hy (show D.K x r ≤ B from hr)⟩
  exact (D.across x r s hs).mono fun _ h => h.1

def conjugates (B : Subgroup G) (g : G) := B.map (MulAut.conj g).toMonoidHom

theorem deep_section {B : Subgroup G} (hB : IsOpen (B : Set G))
    (j : SectionAt q (conjugates B)) :
    ∃ r, Nonempty (SectionAt q (fun z => D.K z r)) := by
  obtain ⟨r,hr⟩ := uniform D B hB
  have sub : ∀ x, ∃ g, D.K x r ≤ conjugates B g := by
    intro x
    obtain ⟨g,hg⟩ := D.meets x
    have hm := Subgroup.map_mono (f := (MulAut.conj g⁻¹).toMonoidHom) (hr _ hg)
    rw [← D.conjugates,inv_smul_smul] at hm
    exact ⟨g⁻¹,hm⟩
  choose f h using sub
  refine ⟨r,⟨⟨fun x => (j.lift (f x)).comp (Subgroup.inclusion (h x)),?_,?_,?_⟩⟩⟩
  · exact fun x => (j.cont (f x)).comp (continuous_subtype_val.subtype_mk _)
  · exact fun x a => j.proj (f x) (Subgroup.inclusion (h x) a)
  · exact fun e x y a b eq => j.equiv e (f x) (f y) (Subgroup.inclusion (h x) a)
      (Subgroup.inclusion (h y) b) eq

theorem deep_hit [Nontrivial V] (smooth : IsSmooth π) (x : T) {r : ℝ≥0}
    (j : SectionAt q (fun z => D.K z r)) :
    ∀ᶠ s in atTop, Hit q π (fun z => D.K z s) x := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨H,hH⟩ := smooth v
  let U := (j.lift x) ⁻¹' (H : Set E)
  have ho : IsOpen U := H.isOpen.preimage (j.cont x)
  have hi := (D.isOpen x r).isOpenMap_subtype_val U ho
  have h1 : (1 : G) ∈ Subtype.val '' U :=
    ⟨1,by change j.lift x 1 ∈ H; rw [map_one]; exact H.one_mem,rfl⟩
  obtain ⟨t,_,ht⟩ := (D.basis x).mem_iff.mp (hi.mem_nhds h1)
  filter_upwards [eventually_ge_atTop r,eventually_ge_atTop t] with s rs ts
  refine ⟨j.restrict id (fun z => D.antitone z rs),v,hv,fun a => ?_⟩
  obtain ⟨b,hb,eb⟩ := ht (D.antitone x ts a.property)
  have e : Subgroup.inclusion (D.antitone x rs) a = b := Subtype.ext eb.symm
  change π (j.lift x (Subgroup.inclusion (D.antitone x rs) a)) v = v
  rw [e]
  exact hH ⟨j.lift x b,hb⟩

theorem least_of_local [Nonempty T] [Nontrivial V] (smooth : IsSmooth π)
    (onto : Function.Surjective q) {B : Subgroup G} (hB : IsOpen (B : Set G))
    (j : SectionAt q (conjugates B)) :
    IsLeast (levels D q π) (sInf (levels D q π)) := by
  obtain ⟨_,⟨k⟩⟩ := deep_section D hB j
  let x := Classical.arbitrary T
  obtain ⟨s,h⟩ := (deep_hit D smooth x k).exists
  exact least onto ⟨s,x,h⟩

end CuspidalInduction.Cover
