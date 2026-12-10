import Langlands.Cohomology.AnalyticGraphRestriction
import Langlands.Cohomology.FiniteGeneratorsNear
import Langlands.Cohomology.FiniteRowRelations
import Mathlib.Algebra.Category.Grp.Zero

/-! # Coherent direct image along a closed analytic graph -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set SheafOfModules TopologicalSpace
open Stacks.SheafOfModules

namespace Langlands.Cohomology.AnalyticGraph

variable {X Y : TopCat.{0}} {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
  {e : X → ι → ℂ} {d : Y → η → ℂ}
  {O : Sheaf (Opens.grothendieckTopology (X : Type)) CommRingCat.{0}}
  {A : Sheaf (Opens.grothendieckTopology (Y : Type)) CommRingCat.{0}}
  (G : AnalyticGraph (κ := κ) e d)
  (C : AnalyticSectionCoordinates O e) (D : AnalyticSectionCoordinates A d)

local notation "R" => LocallyFreeRank.toRingSheaf X O
local notation "S" => LocallyFreeRank.toRingSheaf Y A

/-- Direct image, with the ambient ring acting by restriction to the graph. -/
abbrev modulePushforward (F : SheafOfModules.{0} R) : SheafOfModules.{0} S :=
  (SheafOfModules.pushforward (G.ringHom C D)).obj F

private abbrev preimageHom {U V : Opens Y} (a : V ⟶ U) : G.preimage V ⟶ G.preimage U :=
  (Opens.map G.map).map a

private def offGraph (hG : IsClosed (range G.map)) : Opens Y :=
  ⟨(range G.map)ᶜ, hG.isOpen_compl⟩

private theorem preimage_eq_bot_of_le_offGraph {hG : IsClosed (range G.map)} {U : Opens Y}
    (hU : U ≤ G.offGraph hG) : G.preimage U = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  exact (hU hx ⟨x, rfl⟩).elim

set_option backward.isDefEq.respectTransparency false in
private theorem pushforward_section_eq_of_preimage_eq_bot (F : SheafOfModules.{0} R)
    {U : Opens Y} (hU : G.preimage U = ⊥)
    (s t : ToType ((G.modulePushforward C D F).val.obj (op U))) : s = t := by
  have h : Subsingleton (F.val.obj (op (G.preimage U))) :=
    AddCommGrpCat.subsingleton_of_isZero
      (TopCat.Sheaf.isTerminalOfEqEmpty ((toSheaf _).obj F) hU).isZero
  exact h.elim s t

set_option backward.isDefEq.respectTransparency false in
private theorem pushforward_row_res (F : SheafOfModules.{0} R)
    {U W : Opens Y} {I : Type} [Fintype I] (h : W ⟶ U)
    (s : I → ToType ((G.modulePushforward C D F).val.obj (op U)))
    (a : I → ToType ((S).obj.obj (op W))) :
    (show ToType (F.val.obj (op (G.preimage W))) from
      ∑ j, a j • res (G.modulePushforward C D F) h (s j)) =
      ∑ j, G.restrictSection C D W (a j) • res F (G.preimageHom h) (s j) :=
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem epi_pushforward_cylinder (hG : IsClosed (range G.map))
    (F : SheafOfModules.{0} R) {V : Opens X} {I : Type} [Fintype I]
    (s : I → ToType (F.val.obj (op V))) [Epi (freeToOver F s)] :
    Epi (freeToOver (G.modulePushforward C D F) (U := G.cylinder C D V)
      (fun j => res F (homOfLE (G.preimage_cylinder C D V).le) (s j))) := by
  let B := G.cylinder C D V
  let v : G.preimage B ⟶ V := homOfLE (G.preimage_cylinder C D V).le
  let P := G.modulePushforward C D F
  let r (j : I) : ToType (P.val.obj (op B)) := res F v (s j)
  change Epi (freeToOver P r)
  apply epi_freeToOver P r
  intro W a t y hy
  by_cases hyG : y ∈ range G.map
  · obtain ⟨x, rfl⟩ := hyG
    have hx : x ∈ G.preimage W := hy
    obtain ⟨T, b, hxT, c, hc⟩ := generates_of_epi F s (G.preimageHom a ≫ v) t x hx
    let L := G.liftOpen C D (U := W) T
    let p : L ⟶ W := homOfLE inf_le_left
    have hL : G.preimage L = T := G.preimage_liftOpen C D b.le
    let l : G.preimage L ⟶ T := homOfLE hL.le
    have hxL : G.map x ∈ L := ⟨hy, x, hxT, (G.base_apply_map x).symm⟩
    let c' (j : I) := G.extendTo C D (W := L) inf_le_right (c j)
    refine ⟨L, p, hxL, c', ?_⟩
    have hs := congrArg (res F l) hc
    rw [res_sum_smul, res_res] at hs
    refine hs.trans ((Finset.sum_congr rfl fun j _ => ?_).trans
      (G.pushforward_row_res C D F (p ≫ a) r c').symm)
    rw [show G.restrictSection C D L (c' j) = resR R l (c j) from
      G.restrictSection_extendTo C D inf_le_right hL.le (c j)]
    change _ • res F l (res F (b ≫ G.preimageHom a ≫ v) (s j)) =
      _ • res F (G.preimageHom (p ≫ a)) (res F v (s j))
    rw [res_res, res_res]
    rfl
  · let L := W ⊓ G.offGraph hG
    refine ⟨L, homOfLE inf_le_left, ⟨hy, hyG⟩, fun _ => 0, ?_⟩
    exact G.pushforward_section_eq_of_preimage_eq_bot C D F
      (G.preimage_eq_bot_of_le_offGraph inf_le_right) _ _

set_option backward.isDefEq.respectTransparency false in
private theorem isFiniteType_modulePushforward (hG : IsClosed (range G.map))
    (F : SheafOfModules.{0} R) [F.IsFiniteType] : (G.modulePushforward C D F).IsFiniteType := by
  let P := G.modulePushforward C D F
  apply isFiniteType_of_forall_isFiniteTypeAt P
  intro y
  by_cases hyG : y ∈ range G.map
  · obtain ⟨x, rfl⟩ := hyG
    obtain ⟨V, hxV, I, hI, s, hs⟩ := hasFiniteGeneratorsNear_singleton F x
    let B := G.cylinder C D V
    have hxB : G.map x ∈ B := ⟨x, hxV (mem_singleton x), (G.base_apply_map x).symm⟩
    let r (j : I) : ToType (P.val.obj (op B)) :=
      res F (homOfLE (G.preimage_cylinder C D V).le) (s j)
    let σ : (P.over B).GeneratingSections :=
      ⟨I, fun j => overSection P (r j), G.epi_pushforward_cylinder C D hG F s⟩
    exact ⟨B, hxB, σ, ⟨Finite.of_fintype I⟩⟩
  · let B := G.offGraph hG
    let r : Fin 0 → ToType (P.val.obj (op B)) := Fin.elim0
    have hr : Epi (freeToOver P r) := by
      apply epi_freeToOver P r
      intro W a t z hz
      refine ⟨W, 𝟙 W, hz, Fin.elim0, ?_⟩
      exact G.pushforward_section_eq_of_preimage_eq_bot C D F
        (G.preimage_eq_bot_of_le_offGraph a.le) _ _
    let σ : (P.over B).GeneratingSections := ⟨Fin 0, fun j => overSection P (r j), hr⟩
    exact ⟨B, hyG, σ, ⟨Finite.of_fintype (Fin 0)⟩⟩

private theorem preimage_le_of_le_cylinder {B : Opens Y} {V : Opens X}
    (hB : B ≤ G.cylinder C D V) : G.preimage B ≤ V :=
  (G.preimageHom (homOfLE hB)).le.trans (G.preimage_cylinder C D V).le

set_option backward.isDefEq.respectTransparency false in
private theorem restrictSection_res_extendTo {W B : Opens Y} {V : Opens X}
    (a : W ⟶ B) (hB : B ≤ G.cylinder C D V) (r : O.obj.obj (op V)) :
    G.restrictSection C D W (resR S a (G.extendTo C D hB r)) =
      resR R (homOfLE (G.preimage_le_of_le_cylinder C D (a.le.trans hB))) r := by
  rw [G.restrictSection_res C D, G.restrictSection_extendTo C D hB
    (G.preimage_le_of_le_cylinder C D hB), resR_resR]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem exists_simultaneous_equationCombination {W : Opens Y}
    (hW : W ≤ G.cylinder C D ⊤) {I : Type} [Fintype I]
    (t : I → ToType ((S).obj.obj (op W)))
    (ht : ∀ j, G.restrictSection C D W (t j) = 0) (y : W) :
    ∃ (T : Opens Y) (b : T ⟶ W) (_ : y.val ∈ T) (c : κ → I → ToType ((S).obj.obj (op T))),
      ∀ j, resR S b (t j) = ∑ k, c k j *
        resR S (homOfLE (b.le.trans hW)) (G.equations C D k) := by
  choose V hVW hVC hy c hc using fun j => G.exists_equationCombination_at C D hW (t j) (ht j) y
  let T : Opens Y := W ⊓ ⟨⋂ j, (V j : Set Y), isOpen_iInter_of_finite fun j => (V j).isOpen⟩
  have hTV (j : I) : T ≤ V j := fun _ hz => mem_iInter.mp hz.2 j
  refine ⟨T, homOfLE inf_le_left, ⟨y.2, mem_iInter.mpr hy⟩,
    fun k j => resR S (homOfLE (hTV j)) (c j k), fun j => ?_⟩
  have h := congrArg (resR S (homOfLE (hTV j))) (hc j)
  rw [resR_sum, resR_resR] at h
  refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [resR_mul, resR_resR]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem exists_lifted_relation_difference (hG : IsClosed (range G.map))
    (F : SheafOfModules.{0} R) {U : Opens Y} {I : Type} [Fintype I]
    {s : I → ToType (F.val.obj (op (G.preimage U)))} {x : G.preimage U}
    (P : FiniteRowRelations s x) {B W : Opens Y} (hB : B ≤ G.cylinder C D P.nhd)
    (a : W ⟶ B) (t : I → ToType ((S).obj.obj (op W)))
    (ht : ∑ j, G.restrictSection C D W (t j) •
      res F ((homOfLE (G.preimage_le_of_le_cylinder C D (a.le.trans hB))) ≫ P.inclusion) (s j) = 0)
    (y : W) :
    ∃ (L : Opens Y) (p : L ⟶ W) (_ : y.val ∈ L) (c : P.Rel → ToType ((S).obj.obj (op L))),
      ∀ j, G.restrictSection C D L (resR S p (t j) -
        ∑ l, c l * resR S (p ≫ a) (G.extendTo C D hB (P.row l j))) = 0 := by
  by_cases hyG : y.val ∈ range G.map
  · obtain ⟨z, hz⟩ := hyG
    have hzW : z ∈ G.preimage W := by
      change G.map z ∈ W
      rw [hz]
      exact y.property
    let m : G.preimage W ⟶ P.nhd :=
      homOfLE (G.preimage_le_of_le_cylinder C D (a.le.trans hB))
    obtain ⟨T, b, hzT, c, hc⟩ := P.generates m (fun j => G.restrictSection C D W (t j)) ht ⟨z, hzW⟩
    let L := G.liftOpen C D (U := W) T
    let p : L ⟶ W := homOfLE inf_le_left
    have hL : G.preimage L = T := G.preimage_liftOpen C D b.le
    let l : G.preimage L ⟶ T := homOfLE hL.le
    let c' (k : P.Rel) := G.extendTo C D (W := L) inf_le_right (c k)
    refine ⟨L, p, hz ▸ (show G.map z ∈ L from ⟨hzW, z, hzT, (G.base_apply_map z).symm⟩),
      c', fun j => ?_⟩
    rw [map_sub, G.restrictSection_res C D, map_sum, sub_eq_zero]
    have h := congrArg (resR R l) (hc j)
    rw [resR_sum, resR_resR] at h
    refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_mul, show G.restrictSection C D L (c' k) = resR R l (c k) from
      G.restrictSection_extendTo C D inf_le_right hL.le (c k),
      G.restrictSection_res_extendTo C D, resR_mul, resR_resR]
    rfl
  · let L := W ⊓ G.offGraph hG
    have hL := G.preimage_eq_bot_of_le_offGraph (U := L) inf_le_right
    refine ⟨L, homOfLE inf_le_left, ⟨y.2, hyG⟩, fun _ => 0, fun j => ?_⟩
    apply C.eval_injective _
    funext z
    exact ((eq_bot_iff.mp hL) z.property).elim

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem finiteRowRelations_on_graph (hG : IsClosed (range G.map))
    (F : SheafOfModules.{0} R) [IsCoherent F] {U : Opens Y} {I : Type} [Fintype I]
    (s : I → ToType ((G.modulePushforward C D F).val.obj (op U))) (x : G.preimage U) :
    Nonempty (FiniteRowRelations s ⟨G.map x, x.2⟩) := by
  classical
  let M := G.modulePushforward C D F
  let r : I → ToType (F.val.obj (op (G.preimage U))) := s
  let : (kernel (freeToOver F r)).IsFiniteType :=
    IsCoherent.kernel_isFiniteType _ I (Finite.of_fintype I) (freeToOver F r)
  obtain ⟨P⟩ := finiteRowRelations_of_isFiniteType r x
  let B := G.liftOpen C D (U := U) P.nhd
  let b₀ : B ⟶ U := homOfLE inf_le_left
  have hB : B ≤ G.cylinder C D P.nhd := inf_le_right
  have hBC : B ≤ G.cylinder C D ⊤ := fun _ ⟨_, z, _, hz⟩ => ⟨z, trivial, hz⟩
  let bX : G.preimage B ⟶ P.nhd := homOfLE (G.preimage_le_of_le_cylinder C D hB)
  let u (l : P.Rel) (j : I) := G.extendTo C D hB (P.row l j)
  let v (k : κ × I) (j : I) : ToType ((S).obj.obj (op B)) :=
    if k.2 = j then resR S (homOfLE hBC) (G.equations C D k.1) else 0
  refine ⟨⟨B, b₀, ⟨x.2, x.val, P.mem_nhd, (G.base_apply_map x).symm⟩,
    P.Rel ⊕ (κ × I), inferInstance, Sum.elim u v, ?_, ?_⟩⟩
  · intro l
    cases l with
    | inl l =>
      have h := congrArg (res F bX) (P.isRelation l)
      rw [res_sum_smul, res_zero] at h
      refine (G.pushforward_row_res C D F b₀ s (u l)).trans ((Finset.sum_congr rfl fun j _ => ?_).trans h)
      rw [show G.restrictSection C D B (u l j) = resR R bX (P.row l j) from
        G.restrictSection_extendTo C D hB bX.le (P.row l j), res_res]
      rfl
    | inr k =>
      refine (G.pushforward_row_res C D F b₀ s (v k)).trans ?_
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : k.2 = j
      · rw [show v k j = resR S (homOfLE hBC) (G.equations C D k.1) by simp only [v, hj, ite_true],
          G.restrictSection_equations C D, zero_smul]
      · rw [show v k j = 0 by simp only [v, hj, ite_false], map_zero, zero_smul]
  · intro W a t ht y
    have ht' : ∑ j, G.restrictSection C D W (t j) •
        res F ((homOfLE (G.preimage_le_of_le_cylinder C D (a.le.trans hB))) ≫ P.inclusion) (r j) = 0 :=
      (G.pushforward_row_res C D F (a ≫ b₀) s t).symm.trans ht
    obtain ⟨L, p, hyL, c, hc⟩ := G.exists_lifted_relation_difference C D hG F P hB a t ht' y
    let diff (j : I) : ToType ((S).obj.obj (op L)) :=
      resR S p (t j) - ∑ l, c l * resR S (p ≫ a) (u l j)
    have hLC := p.le.trans (a.le.trans hBC)
    obtain ⟨T, b, hyT, f, hf⟩ :=
      G.exists_simultaneous_equationCombination C D hLC diff hc ⟨y, hyL⟩
    let g : P.Rel ⊕ (κ × I) → ToType ((S).obj.obj (op T)) :=
      Sum.elim (fun l => resR S b (c l)) (fun k => f k.1 k.2)
    refine ⟨T, b ≫ p, hyT, g, fun j => ?_⟩
    have h₁ := hf j
    change resR S b (resR S p (t j) - ∑ l, c l * resR S (p ≫ a) (u l j)) = _ at h₁
    rw [resR_sub, resR_resR, resR_sum] at h₁
    simp only [resR_mul, resR_resR] at h₁
    rw [Fintype.sum_sum_type]
    change _ = (∑ l, resR S b (c l) * resR S ((b ≫ p) ≫ a) (u l j)) +
      ∑ k : κ × I, f k.1 k.2 * resR S ((b ≫ p) ≫ a) (v k j)
    rw [Fintype.sum_prod_type]
    have hv (k : κ) (i : I) : resR S ((b ≫ p) ≫ a) (v (k, i) j) =
        if i = j then resR S (homOfLE (b.le.trans hLC)) (G.equations C D k) else 0 := by
      by_cases hi : i = j
      · simp only [v, hi, ite_true, resR_resR]
        rfl
      · simp only [v, hi, ite_false, resR_zero]
    simp only [hv, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (sub_eq_iff_eq_add.mp h₁).trans (add_comm _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem finiteRowRelations_off_graph (hG : IsClosed (range G.map))
    (F : SheafOfModules.{0} R) {U : Opens Y} {I : Type} [Fintype I]
    (s : I → ToType ((G.modulePushforward C D F).val.obj (op U)))
    (y : U) (hy : y.val ∉ range G.map) : Nonempty (FiniteRowRelations s y) := by
  classical
  let B := U ⊓ G.offGraph hG
  refine ⟨⟨B, homOfLE inf_le_left, ⟨y.2, hy⟩, I, inferInstance,
    fun i j => if i = j then 1 else 0, ?_, ?_⟩⟩
  · intro _
    exact G.pushforward_section_eq_of_preimage_eq_bot C D F
      (G.preimage_eq_bot_of_le_offGraph inf_le_right) _ _
  · intro W a t _ z
    refine ⟨W, 𝟙 W, z.2, t, fun j => ?_⟩
    have h (i : I) : resR S ((𝟙 W) ≫ a) (if i = j then 1 else 0) =
        if i = j then 1 else 0 := by
      by_cases hi : i = j <;> simp only [hi, ite_true, ite_false, resR_one, resR_zero]
    simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _))
      ((S).obj.map_id (op W))) (t j)

set_option backward.isDefEq.respectTransparency false in
/-- The direct image of a coherent analytic module along a graph with
closed image is coherent over the ambient analytic ring. -/
theorem isCoherent_modulePushforward (hG : IsClosed (range G.map))
    (F : SheafOfModules.{0} R) [IsCoherent F] : IsCoherent (G.modulePushforward C D F) := by
  let M := G.modulePushforward C D F
  refine ⟨G.isFiniteType_modulePushforward C D hG F, fun U I hI φ => ?_⟩
  let : Fintype I := Fintype.ofFinite I
  rw [← (M.over U).freeHomEquiv.symm_apply_apply φ, freeHomEquiv_symm_eq_freeToOver]
  apply isFiniteType_kernel_of_finiteRowRelations
  intro y
  by_cases h : y.val ∈ range G.map
  · obtain ⟨x, hx⟩ := h
    have hxU : x ∈ G.preimage U := by
      change G.map x ∈ U
      rw [hx]
      exact y.property
    simpa only [Subtype.coe_eta, hx] using G.finiteRowRelations_on_graph C D hG F _ ⟨x, hxU⟩
  · exact G.finiteRowRelations_off_graph C D hG F _ y h

end Langlands.Cohomology.AnalyticGraph
