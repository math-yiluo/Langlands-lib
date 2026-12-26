import Langlands.Representation.Parahoric.Adjunction
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.CategoryTheory.Adjunction.Unique
import Langlands.Representation.Parahoric.Inflation

/-! # Parahoric restriction and induction in stages -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
namespace Langlands.Parahoric.Pair

open CategoryTheory SmoothRep
open scoped Pointwise
universe u

variable {G L H : Type u} [Group G] [Group L] [Group H]
  [TopologicalSpace G] [TopologicalSpace L] [TopologicalSpace H]
  {ι : L →* G} {κ : H →* L} (D : Pair ι) (E : Pair κ)

/-- Combine the first and the opposite factors along the two Levi homomorphisms. -/
def stages : Pair (ι.comp κ) where
  U := D.U ⊔ E.U.map ι
  V := D.V ⊔ E.V.map ι
  cont := D.cont.comp E.cont
  normU h := Subgroup.inf_normalizer_le_normalizer_sup _ _
    ⟨D.normU (κ h), Subgroup.le_normalizer_map ι ⟨κ h, E.normU h, rfl⟩⟩
  normV h := Subgroup.inf_normalizer_le_normalizer_sup _ _
    ⟨D.normV (κ h), Subgroup.le_normalizer_map ι ⟨κ h, E.normV h, rfl⟩⟩

omit [TopologicalSpace G] [TopologicalSpace L] in
private theorem map_le_norm (A : Subgroup G) (B : Subgroup L)
    (hn : ∀ l, ι l ∈ Subgroup.normalizer (A : Set G)) :
    B.map ι ≤ Subgroup.normalizer (A : Set G) := by
  rintro _ ⟨l, _, rfl⟩
  exact hn l

/-- Factorization of the combined positive subgroup. -/
theorem stages_U : ((D.stages E).U : Set G) = (D.U : Set G) * (E.U.map ι : Set G) :=
  Subgroup.coe_mul_of_right_le_normalizer_left _ _ (map_le_norm _ _ D.normU)

/-- Factorization of the combined opposite subgroup. -/
theorem stages_V : ((D.stages E).V : Set G) = (E.V.map ι : Set G) * (D.V : Set G) := by
  change ((D.V ⊔ E.V.map ι : Subgroup G) : Set G) = _
  rw [sup_comm, Subgroup.coe_mul_of_left_le_normalizer_right _ _ (map_le_norm _ _ D.normV)]

variable [IsTopologicalGroup G] [CompactSpace G]

private theorem avg_join (N : S G) (A B : Subgroup G)
    (hn : B ≤ Subgroup.normalizer (A : Set G)) (x : N) :
    avg N B (avg N A x) = avg N (A ⊔ B) x := by
  rw [sup_comm]
  apply avg_product N B A _ le_sup_left le_sup_right _ x
  intro g hg
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hn] at hg
  exact hg

private theorem avg_swap (N : S G) (A B : Subgroup G)
    (hn : B ≤ Subgroup.normalizer (A : Set G)) (x : N) :
    avg N B (avg N A x) = avg N A (avg N B x) := by
  rw [avg_join N A B hn]
  symm
  apply avg_product N A B _ le_sup_left le_sup_right _ x
  intro g hg
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left _ _ hn] at hg
  exact hg

variable [IsTopologicalGroup L] [CompactSpace L]

theorem avg_res_val (N : S G) (A : Subgroup L) (x : D.res.obj N) :
    (avg (D.res.obj N) A x).val = avg N (A.map ι) x.val :=
  avg_transport (D.res.obj N) A N _ ι rfl (hom (D.op N)).range.toSubmodule.subtype
    (fun _ _ => rfl) x

/-- The two successive ordered projections give exactly the single projection. -/
theorem stages_project (N : S G) (x : N) :
    (hom (E.project (D.res.obj N)) (hom (D.project N) x)).val.val =
      (hom ((D.stages E).project N) x).val := by
  rw [E.project_val, avg_res_val, avg_res_val, D.project_val,
    avg_swap N D.U _ (map_le_norm _ E.V D.normU),
    avg_join N D.U _ (map_le_norm _ E.U D.normU),
    avg_join N D.V _ (map_le_norm _ E.V D.normV)]
  rfl

private theorem stages_mem (N : S G) (x : E.res.obj (D.res.obj N)) :
    x.val.val ∈ (hom ((D.stages E).op N)).range.toSubmodule := by
  obtain ⟨y, hy⟩ := E.project_surjective (D.res.obj N) x
  obtain ⟨z, hz⟩ := D.project_surjective N y
  have hx : hom (E.project (D.res.obj N)) (hom (D.project N) z) = x :=
    (congrArg (hom (E.project (D.res.obj N))) hz).trans hy
  exact ⟨z, (D.stages_project E N z).symm.trans
    (congrArg (fun a : E.res.obj (D.res.obj N) => a.val.val) hx)⟩

private def stagesLinear (N : S G) : E.res.obj (D.res.obj N) →ₗ[ℂ] (D.stages E).res.obj N where
  toFun x := ⟨x.val.val, D.stages_mem E N x⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private theorem stagesLinear_val (N : S G) (x : E.res.obj (D.res.obj N)) :
    (D.stagesLinear E N x).val = x.val.val :=
  Subtype.coe_mk x.val.val (D.stages_mem E N x)

omit [IsTopologicalGroup L] [CompactSpace L] in
theorem res_action_val (N : S G) (g : L) (x : D.res.obj N) :
    ((D.res.obj N).representation g x).val = N.representation (ι g) x.val := rfl

private theorem stagesLinear_equivariant (N : S G) (g : H) (x : E.res.obj (D.res.obj N)) :
    D.stagesLinear E N ((E.res.obj (D.res.obj N)).representation g x) =
      ((D.stages E).res.obj N).representation g (D.stagesLinear E N x) := by
  apply Subtype.ext
  rw [stagesLinear_val, E.res_action_val, D.res_action_val,
    (D.stages E).res_action_val, stagesLinear_val]
  rfl

/-- Forget the intermediate image in a twice-restricted vector. -/
def stagesApp (N : S G) : E.res.obj (D.res.obj N) ⟶ (D.stages E).res.obj N := ofHom
  { toLinearMap := D.stagesLinear E N
    isIntertwining' g := LinearMap.ext (D.stagesLinear_equivariant E N g) }

theorem stagesApp_val (N : S G) (x : E.res.obj (D.res.obj N)) :
    (hom (D.stagesApp E N) x).val = x.val.val := D.stagesLinear_val E N x

private theorem stagesApp_natural_apply {N N' : S G} (f : N ⟶ N')
    (x : E.res.obj (D.res.obj N)) :
    hom (D.stagesApp E N') (hom (E.res.map (D.res.map f)) x) =
    hom ((D.stages E).res.map f) (hom (D.stagesApp E N) x) := by
  apply Subtype.ext
  rw [stagesApp_val, E.res_map_val, D.res_map_val, (D.stages E).res_map_val,
    stagesApp_val]

theorem stagesApp_natural {N N' : S G} (f : N ⟶ N') :
    E.res.map (D.res.map f) ≫ D.stagesApp E N' = D.stagesApp E N ≫ (D.stages E).res.map f :=
  hom_ext (D.stagesApp_natural_apply E f)

theorem stagesApp_bijective (N : S G) : Function.Bijective (hom (D.stagesApp E N)) := by
  constructor
  · intro x y h
    have he := congrArg (fun z : (D.stages E).res.obj N => z.val) h
    exact Subtype.ext (Subtype.ext (((D.stagesApp_val E N x).symm.trans he).trans
      (D.stagesApp_val E N y)))
  · intro y
    obtain ⟨x,rfl⟩ := (D.stages E).project_surjective N y
    exact ⟨hom (E.project (D.res.obj N)) (hom (D.project N) x),
      Subtype.ext ((D.stagesApp_val E N _).trans (D.stages_project E N x))⟩

/-- Natural transitivity of restriction. -/
def stagesRes : D.res ⋙ E.res ≅ (D.stages E).res :=
  NatIso.ofComponents (fun X => SmoothRep.mkIso ((hom (D.stagesApp E X)).ofBijective
    (D.stagesApp_bijective E X))) (fun f => D.stagesApp_natural E f)

theorem stagesRes_apply (N : S G) (x : E.res.obj (D.res.obj N)) :
    (hom ((D.stagesRes E).hom.app N) x).val = x.val.val := D.stagesApp_val E N x

theorem stagesRes_inv_project (N : S G) (x : N) :
    hom ((D.stagesRes E).inv.app N) (hom ((D.stages E).project N) x) =
      hom (E.project (D.res.obj N)) (hom (D.project N) x) := by
  have he : hom ((D.stagesRes E).hom.app N)
      (hom (E.project (D.res.obj N)) (hom (D.project N) x)) =
      hom ((D.stages E).project N) x :=
      Subtype.ext ((D.stagesRes_apply E N _).trans (D.stages_project E N x))
  rw [← he]
  exact congrArg (fun f => hom f (hom (E.project (D.res.obj N)) (hom (D.project N) x)))
    ((D.stagesRes E).hom_inv_id_app N)

variable [T2Space G] [TotallyDisconnectedSpace G] [T2Space L] [TotallyDisconnectedSpace L]
  [IsTopologicalGroup H] [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- Induction in stages for smooth complex representations of profinite groups. -/
def stagesInd : E.ind ⋙ D.ind ≅ (D.stages E).ind :=
  ((D.rightAdj.comp E.rightAdj).ofNatIsoLeft (D.stagesRes E)).rightAdjointUniq
    (D.stages E).rightAdj

/-- On nested functions the transitivity map evaluates the inner function at one. -/
theorem stagesInd_apply (M : S H) (x : D.ind.obj (E.ind.obj M)) (g : G) :
    ev (ι.comp κ) M g (hom ((D.stagesInd E).hom.app M) x).val =
      ev κ M 1 (ev ι (E.ind.obj M) g x.val).val := by
  let a := (D.rightAdj.comp E.rightAdj).ofNatIsoLeft (D.stagesRes E)
  let N := D.ind.obj (E.ind.obj M)
  have he : (D.stagesInd E).hom.app M =
      (D.stages E).rightAdj.homEquiv N M (a.counit.app M) :=
    ((D.stages E).rightAdj.homEquiv N M).symm_apply_eq.mp
      (Adjunction.homEquiv_symm_rightAdjointUniq_hom_app a (D.stages E).rightAdj M)
  rw [he]
  refine ((D.stages E).rightAdj_apply (N := N) (M := M) (a.counit.app M) x g).trans ?_
  change hom ((D.rightAdj.comp E.rightAdj).counit.app M)
    (hom ((D.stagesRes E).inv.app N)
      (hom ((D.stages E).project N) (N.representation g x))) = _
  rw [stagesRes_inv_project, Adjunction.comp_counit_app]
  change hom (E.rightAdj.counit.app M)
    (hom (E.res.map (D.rightAdj.counit.app (E.ind.obj M)))
      (hom (E.project (D.res.obj N)) (hom (D.project N) (N.representation g x)))) = _
  have hp := E.project_natural (N := D.res.obj N) (N' := E.ind.obj M)
    (D.rightAdj.counit.app (E.ind.obj M)) (hom (D.project N) (N.representation g x))
  refine (congrArg (hom (E.rightAdj.counit.app M)) hp.symm).trans ?_
  refine (E.rightCounit_apply M _).trans ?_
  apply congrArg (fun z : E.ind.obj M => ev κ M 1 z.val)
  refine (D.rightCounit_apply (E.ind.obj M) (N.representation g x)).trans ?_
  exact (ev_action ι (E.ind.obj M) g 1 x.val).trans (by rw [one_mul])

end Langlands.Parahoric.Pair
