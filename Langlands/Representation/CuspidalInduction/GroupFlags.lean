import Langlands.Representation.CuspidalInduction.LiftProduct
/-! Test compatibility of parahoric decompositions in the ambient
group, keeping intersections with both small and large subgroups. -/
noncomputable section
namespace CuspidalInduction
open Langlands Langlands.Parahoric
universe u
variable {G : Type u} [Group G] {K J L B C E : Subgroup G}

theorem product_of_normalizes (stable : ∀ l ∈ L, MovesGroup l J J)
    {g : G} (hg : g ∈ L ⊔ J) : ∃ l ∈ L, ∃ j ∈ J, l*j = g := by
  let P : Subgroup G :=
    { carrier := {x | ∃ l ∈ L, ∃ j ∈ J, l*j = x}
      one_mem' := ⟨1,L.one_mem,1,J.one_mem,one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
        refine ⟨_,L.mul_mem ha hc,_,J.mul_mem (((stable c hc).inv b).mp hb) hd,?_⟩
        group
      inv_mem' := by
        rintro _ ⟨a,ha,b,hb,rfl⟩
        refine ⟨_,L.inv_mem ha,_,((stable a ha) _).mp (J.inv_mem hb),?_⟩
        group }
  have sub : L ⊔ J ≤ P := sup_le (fun a ha => ⟨a,ha,1,J.one_mem,mul_one a⟩)
    (fun b hb => ⟨1,L.one_mem,b,hb,one_mul b⟩)
  exact sub hg

def CompatibleGroups (U Q V R : Subgroup G) : Prop :=
  Pair.Factors U V R ∧ Pair.Factors Q V R ∧ Pair.Factors V U Q ∧ Pair.Factors R U Q

theorem factors_of_map (A U Q : Subgroup K)
    (test : Pair.Factors (A.map K.subtype) (U.map K.subtype) (Q.map K.subtype)) :
    Pair.Factors A U Q := by
  have lift {B : Subgroup K} {b : K} (hb : b.val ∈ B.map K.subtype) : b ∈ B := by
    obtain ⟨c,hc,e⟩ := hb
    exact (show c = b from Subtype.ext e) ▸ hc
  intro g hg
  obtain ⟨_,⟨⟨a,ha,rfl⟩,hu⟩,_,⟨⟨b,hb,rfl⟩,hq⟩,e⟩ := test g.val ⟨g,hg,rfl⟩
  exact ⟨a,⟨ha,lift hu⟩,b,⟨hb,lift hq⟩,Subtype.ext e⟩

theorem factors_left (norm : ∀ e ∈ E, MovesGroup e K K) (sub : E ≤ B)
    (test : Pair.Factors K B C) : Pair.Factors (K ⊔ E) B C := by
  intro g hg
  rw [sup_comm] at hg
  obtain ⟨e,he,k,hk,rfl⟩ := product_of_normalizes norm hg
  obtain ⟨b,hb,c,hc,rfl⟩ := test k hk
  exact ⟨e*b,⟨(K ⊔ E).mul_mem (Subgroup.mem_sup_right he)
    (Subgroup.mem_sup_left hb.1),B.mul_mem (sub he) hb.2⟩,
    c,⟨Subgroup.mem_sup_left hc.1,hc.2⟩,mul_assoc _ _ _⟩

theorem swap_factors (h : Pair.Factors K B C) : Pair.Factors K C B := by
  intro g hg
  obtain ⟨b,hb,c,hc,e⟩ := h _ (K.inv_mem hg)
  exact ⟨_,(K ⊓ C).inv_mem hc,_,(K ⊓ B).inv_mem hb,by rw [← mul_inv_rev,e,inv_inv]⟩

theorem factors_right (norm : ∀ e ∈ E, MovesGroup e K K) (sub : E ≤ C)
    (test : Pair.Factors K B C) : Pair.Factors (K ⊔ E) B C :=
  swap_factors (factors_left norm sub (swap_factors test))

variable [TopologicalSpace G] {U Q V R : Subgroup G}

theorem AtPoint.compat_from_groups (P : AtPoint K L U Q) (T : AtPoint K L V R)
    (test : CompatibleGroups (U ⊓ K) (Q ⊓ K) (V ⊓ K) (R ⊓ K)) :
    P.D.Compatible T.D := by
  rw [← P.pos,← P.neg,← T.pos,← T.neg] at test
  exact ⟨factors_of_map _ _ _ test.1,factors_of_map _ _ _ test.2.1,
    factors_of_map _ _ _ test.2.2.1,factors_of_map _ _ _ test.2.2.2⟩

theorem AtPoint.staged (P : AtPoint K L U Q) (T : AtPoint K J V R) (B : AtPoint J L U Q)
    (test : CompatibleGroups (U ⊓ K) (Q ⊓ K) ((V ⊓ K) ⊔ (U ⊓ J)) ((R ⊓ K) ⊔ (Q ⊓ J))) :
    P.D.Compatible (T.D.stages B.D) := by
  have pos : (T.D.stages B.D).U.map K.subtype = (V ⊓ K) ⊔ (U ⊓ J) := by
    rw [Pair.stages,Subgroup.map_sup,T.pos,Subgroup.map_map]
    exact congrArg (fun W => (V ⊓ K) ⊔ W) B.pos
  have neg : (T.D.stages B.D).V.map K.subtype = (R ⊓ K) ⊔ (Q ⊓ J) := by
    rw [Pair.stages,Subgroup.map_sup,T.neg,Subgroup.map_map]
    exact congrArg (fun W => (R ⊓ K) ⊔ W) B.neg
  rw [← P.pos,← P.neg,← pos,← neg] at test
  exact ⟨factors_of_map _ _ _ test.1,factors_of_map _ _ _ test.2.1,
    factors_of_map _ _ _ test.2.2.1,factors_of_map _ _ _ test.2.2.2⟩

end CuspidalInduction
