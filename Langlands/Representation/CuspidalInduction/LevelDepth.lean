import Langlands.Representation.CuspidalInduction.Occurrence
import Langlands.Representation.CuspidalInduction.CoverLevel

/-! Genuine fixed vectors for a full preimage force a trivial kernel.
This includes the case of a trivial cover, where all levels split.
For a least occurring section, the auxiliary filtration realizes
the same depth and the same starting spaces. -/
noncomputable section
namespace CuspidalInduction.Cover
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}

variable {V W : Type*} [AddCommGroup V] [Module κ V] [AddCommGroup W] [Module κ W]
    {π : Representation κ E V} {σ : Representation κ E W}
    {χ : q.ker →* κˣ} {K : T → Subgroup G} {j : SectionAt q K}

theorem section_of_injective (ext : Extension q) (inj : Function.Injective q)
    (K : T → Subgroup G) : Nonempty (SectionAt q K) := by
  let f := MulEquiv.ofBijective q ⟨inj,ext.onto⟩
  have proj (a : G) : q (f.symm a) = a := f.apply_symm_apply a
  have hc : Continuous f.symm := by
    rw [continuous_def]
    intro S hs
    have he : f.symm ⁻¹' S = q '' S := by
      ext a
      constructor
      · exact fun h => ⟨_,h,proj a⟩
      rintro ⟨x,hx,rfl⟩
      change f.symm (f x) ∈ S
      rwa [f.symm_apply_apply]
    rw [he]
    exact ext.opened _ hs
  refine ⟨⟨fun x => f.symm.toMonoidHom.comp (K x).subtype,
    fun _ => hc.comp continuous_subtype_val,fun _ a => proj a.val,?_⟩⟩
  intro e x y a b eq
  apply inj
  change q (f.symm b.val) = q (e * f.symm a.val * e⁻¹)
  rw [map_mul,map_mul,map_inv,proj,proj,eq]

variable [TopologicalSpace T] [MulAction G T] (D : DepthGeometry G T) {r : ℝ≥0}

theorem depth_level (ext : Extension q) (gen : Genuine χ π)
    {j : SectionAt q (fun x => D.K x r)} (occ : Appears j π)
    (min : ∀ s, ∀ k : SectionAt q (fun x => D.K x s), Appears k π → r ≤ s) :
    depth π (level D j) = r := by
  have least : IsLeast (depths π (level D j)) r := by
    constructor
    · obtain ⟨x,hx⟩ := Appears.occurs.mp occ
      exact ⟨x,by rwa [level_eq]⟩
    rintro s ⟨x,hx⟩
    by_contra lt
    rw [level,ite_eq_right lt] at hx
    obtain ⟨k⟩ := section_of_injective ext (trivial_kernel gen hx) (fun z => D.K z s)
    obtain ⟨v,n,hv⟩ := hx
    exact lt (min s k ⟨x,v,n,fun b => hv ⟨k.lift x b,by
      change q (k.lift x b) ∈ D.K x s
      rw [k.proj]
      exact b.property⟩⟩)
  exact least.csInf_eq

end CuspidalInduction.Cover
