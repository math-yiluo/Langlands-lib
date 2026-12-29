import Langlands.Representation.Parahoric.Coefficients.Functors
import Langlands.Representation.Parahoric.Stages

/-! # Restriction in stages over fields of invertible pro-order -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
namespace Langlands.Parahoric.Coefficients

open CategoryTheory SmoothRep Compact
open scoped Pointwise
universe u v

variable {k : Type v} [Field k] {G L H : Type u} [Group G] [Group L] [Group H]
  [TopologicalSpace G] [TopologicalSpace L] [TopologicalSpace H]
  {ι : L →* G} {κ : H →* L} (D : Pair ι) (E : Pair κ)

omit [TopologicalSpace G] [TopologicalSpace L] in
private theorem map_le_norm (A : Subgroup G) (B : Subgroup L)
    (hn : ∀ l, ι l ∈ Subgroup.normalizer (A : Set G)) :
    B.map ι ≤ Subgroup.normalizer (A : Set G) := by
  rintro _ ⟨l, _, rfl⟩
  exact hn l

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (hG : InvertibleProOrder k G)

private theorem avg_join (N : S k G) (A B : Subgroup G)
    (hn : B ≤ Subgroup.normalizer (A : Set G)) (x : N) :
    avg hG N B (avg hG N A x) = avg hG N (A ⊔ B) x := by
  rw [sup_comm]
  apply avg_product hG N B A _ le_sup_left le_sup_right _ x
  intro g hg
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hn] at hg
  exact hg

private theorem avg_swap (N : S k G) (A B : Subgroup G)
    (hn : B ≤ Subgroup.normalizer (A : Set G)) (x : N) :
    avg hG N B (avg hG N A x) = avg hG N A (avg hG N B x) := by
  rw [avg_join hG N A B hn]
  symm
  apply avg_product hG N A B _ le_sup_left le_sup_right _ x
  intro g hg
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left _ _ hn] at hg
  exact hg

variable [IsTopologicalGroup L] [CompactSpace L] [T2Space L] [TotallyDisconnectedSpace L]
  (hL : InvertibleProOrder k L)

/-- The inner ordered average after the outer one, on the full underlying space. -/
theorem stages_op (N : S k G) (x : N) :
    hom (op E hL ((pull ι D.cont).obj N)) (hom (op D hG N) x) =
      hom (op (D.stages E) hG N) x := by
  have ht (A : Subgroup L) (y : N) :
      avg hL ((pull ι D.cont).obj N) A y = avg hG N (A.map ι) y :=
    avg_transport hL hG ((pull ι D.cont).obj N) A N _ ι rfl LinearMap.id (fun _ _ => rfl) y
  let P := (pull ι D.cont).obj N
  change avg hL P E.U (avg hL P E.V (avg hG N D.U (avg hG N D.V x))) = _
  rw [ht, ht, avg_swap hG N D.U _ (map_le_norm _ E.V D.normU),
    avg_join hG N D.U _ (map_le_norm _ E.U D.normU),
    avg_join hG N D.V _ (map_le_norm _ E.V D.normV)]
  rfl

/-- Averaging on the first image is ambient averaging over the mapped subgroup. -/
theorem avg_res_val (N : S k G) (A : Subgroup L) (x : (res D hG).obj N) :
    (avg hL ((res D hG).obj N) A x).val = avg hG N (A.map ι) x.val :=
  avg_transport hL hG ((res D hG).obj N) A N _ ι rfl (hom (op D hG N)).range.toSubmodule.subtype
    (fun _ _ => rfl) x

/-- The successive maps onto the two images agree with the single ordered projection. -/
theorem stages_project (N : S k G) (x : N) :
    (hom (project E hL ((res D hG).obj N)) (hom (project D hG N) x)).val.val =
      (hom (project (D.stages E) hG N) x).val := by
  let i : (res D hG).obj N ⟶ (pull ι D.cont).obj N := ofHom
    { toLinearMap := (hom (op D hG N)).range.toSubmodule.subtype
      isIntertwining' _ := rfl }
  refine Eq.trans ?_ (stages_op D E hG hL N x)
  change hom i (avg hL _ E.U (avg hL _ E.V (hom (project D hG N) x))) = _
  rw [avg_natural hL E.U (hom i), avg_natural hL E.V (hom i)]
  rfl

private theorem stages_mem (N : S k G) (x : (res E hL).obj ((res D hG).obj N)) :
    x.val.val ∈ (hom (op (D.stages E) hG N)).range.toSubmodule := by
  obtain ⟨y,rfl⟩ := project_surjective E hL _ x
  obtain ⟨z,rfl⟩ := project_surjective D hG N y
  exact ⟨z, (stages_project D E hG hL N z).symm⟩

/-- Remove the intermediate subtype from a twice-restricted vector. -/
def stagesApp (N : S k G) :
    (res E hL).obj ((res D hG).obj N) ⟶ (res (D.stages E) hG).obj N := ofHom
  { toFun x := ⟨x.val.val, stages_mem D E hG hL N x⟩
    map_add' _ _ := Subtype.ext rfl
    map_smul' _ _ := Subtype.ext rfl
    isIntertwining' _ := LinearMap.ext fun _ => Subtype.ext rfl }

private theorem stagesApp_bijective (N : S k G) :
    Function.Bijective (hom (stagesApp D E hG hL N)) := by
  constructor
  · intro x y h
    have he := congrArg (fun z : (res (D.stages E) hG).obj N => z.val) h
    exact Subtype.ext (Subtype.ext he)
  · intro y
    obtain ⟨x,rfl⟩ := project_surjective (D.stages E) hG N y
    exact ⟨hom (project E hL ((res D hG).obj N)) (hom (project D hG N) x),
      Subtype.ext (stages_project D E hG hL N x)⟩

/-- Transitivity for the ordered image restriction functors. -/
def stagesRes : res D hG ⋙ res E hL ≅ res (D.stages E) hG :=
  NatIso.ofComponents (fun X => SmoothRep.mkIso ((hom (stagesApp D E hG hL X)).ofBijective
    (stagesApp_bijective D E hG hL X))) (fun _ => hom_ext fun _ => Subtype.ext rfl)

theorem stagesRes_apply (N : S k G) (x : (res E hL).obj ((res D hG).obj N)) :
    (hom ((stagesRes D E hG hL).hom.app N) x).val = x.val.val := rfl

theorem stagesRes_project (N : S k G) (x : N) :
    hom ((stagesRes D E hG hL).hom.app N)
      (hom (project E hL ((res D hG).obj N)) (hom (project D hG N) x)) =
      hom (project (D.stages E) hG N) x :=
  Subtype.ext (stages_project D E hG hL N x)

theorem stagesRes_inv_project (N : S k G) (x : N) :
    hom ((stagesRes D E hG hL).inv.app N) (hom (project (D.stages E) hG N) x) =
      hom (project E hL ((res D hG).obj N)) (hom (project D hG N) x) := by
  rw [← stagesRes_project D E hG hL]
  exact congrArg (fun f => hom f (hom (project E hL ((res D hG).obj N)) (hom (project D hG N) x)))
    ((stagesRes D E hG hL).hom_inv_id_app N)

end Langlands.Parahoric.Coefficients
