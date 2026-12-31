import Langlands.Representation.CuspidalInduction.SectionImage
import Langlands.Representation.CuspidalInduction.SmallAgreement

/-! Continuous radical lifts, using local agreement at the identity.
A section on the depth union determines the same homomorphisms
as every other such section on contracted subgroups. -/
noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}

namespace SectionAt
variable {K : T → Subgroup G} (j : SectionAt q K) {U : Subgroup G} (h : Paired K U)

theorem exists_over (a : U) : ∃ e ∈ j.above h, q e = a.val :=
  show a.val ∈ (j.above h).map q by rw [j.projects];exact a.property

def onGroup : U →* E where
  toFun a := (j.exists_over h a).choose
  map_one' := j.injective ((j.exists_over h 1).choose_spec.1.2)
    (j.above h).one_mem.2 ((j.exists_over h 1).choose_spec.2.trans (map_one q).symm)
  map_mul' a b := by
    apply j.injective ((j.exists_over h _).choose_spec.1.2)
      ((j.above h).mul_mem (j.exists_over h a).choose_spec.1 (j.exists_over h b).choose_spec.1).2
    rw [(j.exists_over h _).choose_spec.2,map_mul,(j.exists_over h a).choose_spec.2,
      (j.exists_over h b).choose_spec.2]
    rfl

theorem over_proj (a : U) : q (j.onGroup h a) = a.val :=
  (j.exists_over h a).choose_spec.2

theorem over_mem (a : U) : j.onGroup h a ∈ j.image :=
  (j.exists_over h a).choose_spec.1.2

theorem over_range : (j.onGroup h).range = j.above h := by
  ext e
  constructor
  · rintro ⟨a,rfl⟩
    exact (j.exists_over h a).choose_spec.1
  intro he
  exact ⟨⟨_,he.1⟩,j.injective (j.over_mem h _) he.2 (j.over_proj h _)⟩

theorem over_lift [IsTopologicalGroup G] [IsTopologicalGroup E]
    (op : ∀ x, IsOpen (K x : Set G)) : Continuous (j.onGroup h) ∧
      ∀ a : U, q (j.onGroup h a) = a.val := by
  refine ⟨continuous_of_continuousAt_one _ ?_,j.over_proj h⟩
  obtain ⟨x,_,_⟩ := h 1 U.one_mem 1 U.one_mem
  rw [ContinuousAt,map_one]
  intro W hW
  have hi : (j.lift x) ⁻¹' W ∈ 𝓝 (1 : K x) :=
    (j.cont x).continuousAt (by rw [map_one];exact hW)
  obtain ⟨O,ho,he⟩ := (mem_nhds_subtype _ _ _).mp hi
  have hx : ∀ᶠ a : U in 𝓝 1, a.val ∈ (K x : Set G) ∩ O :=
    (continuous_subtype_val.tendsto (1 : U)).eventually_mem
      (inter_mem ((op x).mem_nhds (K x).one_mem) ho)
  change (j.onGroup h) ⁻¹' W ∈ 𝓝 (1 : U)
  filter_upwards [hx] with a ha
  change j.onGroup h a ∈ W
  let b : K x := ⟨a.val,ha.1⟩
  rw [j.unique (j.over_mem h a) b (j.over_proj h a).symm]
  exact he (a := b) ha.2

theorem over_equiv [IsTopologicalGroup G] [IsTopologicalGroup E]
    (op : ∀ x, IsOpen (K x : Set G))
    (stable : ∀ g : G, ∀ x, ∃ y, MovesGroup g (K x) (K y))
    {P : Subgroup G} (norm : ∀ g ∈ P, ∀ a ∈ U, g*a*g⁻¹ ∈ U) :
    (Continuous (j.onGroup h) ∧ ∀ a : U, q (j.onGroup h a) = a.val) ∧
      ∀ e : E, q e ∈ P → ∀ a : U,
        ∃ b : U, b.val = q e * a.val * (q e)⁻¹ ∧ j.onGroup h b = e * j.onGroup h a * e⁻¹ := by
  refine ⟨j.over_lift h op,?_⟩
  intro e he a
  let b : U := ⟨_,norm _ he _ a.property⟩
  refine ⟨b,rfl,j.injective (j.over_mem h b) (j.conjugate e _ (j.over_mem h a) (stable _)) ?_⟩
  rw [map_mul,map_mul,map_inv,j.over_proj,j.over_proj]

theorem unique_over {S : Type*} {L : S → Subgroup G} (k : SectionAt q L) (l : Paired L U)
    [IsTopologicalGroup E] [T2Space E] (hp : Extension q) (op : ∀ x, IsOpen (K x : Set G))
    (ol : ∀ y, IsOpen (L y : Set G)) (small : ∀ a ∈ U, Small a) :
    j.onGroup h = k.onGroup l := by
  ext a
  obtain ⟨x,b,eb⟩ := j.over_mem h a
  obtain ⟨y,c,ec⟩ := k.over_mem l a
  have ex : b.val = a.val := by rw [← j.proj,eb,j.over_proj]
  have ey : c.val = a.val := by rw [← k.proj,ec,k.over_proj]
  rw [← eb,← ec]
  exact small_agree hp j k (op _) (ol _) b c (ex.trans ey.symm)
    (small _ (ex.symm ▸ a.property))

end SectionAt
end CuspidalInduction.Cover
