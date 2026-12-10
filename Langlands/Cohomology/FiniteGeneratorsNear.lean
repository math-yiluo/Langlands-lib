import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkFreeCover
import Mathlib.Topology.Sheaves.SheafCondition.PairwiseIntersections

/-! # Finite generation on neighborhoods -/

open CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace
open Stacks.SheafOfModules

namespace Langlands.Cohomology

universe u

variable {X : TopCat.{u}}
variable {R : Sheaf (Opens.grothendieckTopology (X : Type u)) RingCat.{u}}
variable (M : SheafOfModules.{u} R)

/-- A finite family of sections generates the sheaf on an open neighborhood of `K`. -/
def HasFiniteGeneratorsNear (K : Set X) : Prop :=
  ∃ (U : Opens X), K ⊆ (U : Set X) ∧ ∃ (ι : Type u) (_ : Fintype ι)
    (s : ι → ToType (M.val.obj (op U))), Epi (freeToOver M s)

theorem hasFiniteGeneratorsNear_singleton [M.IsFiniteType] (x : X) :
    HasFiniteGeneratorsNear M {x} := by
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff _ σ.X).mp σ.coversTop).exists_mem x
  let G := σ.generators i
  have : Finite G.I := (hσ.isFiniteType i).finite
  let s (j : G.I) := (G.s j).eval (op (Over.mk (𝟙 (σ.X i))))
  have hfree : freeToOver M s = (M.over (σ.X i)).freeHomEquiv.symm G.s := by
    unfold freeToOver
    exact congrArg _ (funext fun j => overSection_eval_eq M (G.s j))
  exact ⟨σ.X i, singleton_subset_iff.mpr hi, G.I, Fintype.ofFinite G.I, s,
    hfree.symm ▸ G.epi⟩

theorem HasFiniteGeneratorsNear.exists_open {K : Set X} (h : HasFiniteGeneratorsNear M K) :
    ∃ U : Opens X, K ⊆ (U : Set X) ∧ ∀ L ⊆ (U : Set X), HasFiniteGeneratorsNear M L := by
  obtain ⟨U, hKU, ι, hι, s, hs⟩ := h
  exact ⟨U, hKU, fun _ hLU => ⟨U, hLU, ι, hι, s, hs⟩⟩

/-- If the restrictions of a generating row are combinations of another row,
that row generates on the smaller open. -/
theorem epi_freeToOver_of_section_combinations {U V : Opens X} (f : V ⟶ U)
    {ι κ : Type u} [Fintype ι] [Fintype κ]
    {s : ι → ToType (M.val.obj (op U))} [Epi (freeToOver M s)]
    (t : κ → ToType (M.val.obj (op V)))
    (h : ∀ i, ∃ d : κ → ToType (R.obj.obj (op V)), res M f (s i) = ∑ j, d j • t j) :
    Epi (freeToOver M t) := by
  classical
  choose d hd using h
  apply epi_freeToOver M t
  intro W g w x hx
  obtain ⟨W', g', hx', c, hc⟩ := generates_of_epi M s (g ≫ f) w x hx
  have hres (i : ι) : res M (g' ≫ (g ≫ f)) (s i) =
      ∑ j, resR R (g' ≫ g) (d i j) • res M (g' ≫ g) (t j) := by
    calc
      res M (g' ≫ (g ≫ f)) (s i) = res M ((g' ≫ g) ≫ f) (s i) :=
        congrArg (fun k => res M k (s i)) (Subsingleton.elim _ _)
      _ = res M (g' ≫ g) (res M f (s i)) := (res_res M f (g' ≫ g) (s i)).symm
      _ = res M (g' ≫ g) (∑ j, d i j • t j) := congrArg (res M (g' ≫ g)) (hd i)
      _ = _ := res_sum_smul M (g' ≫ g) Finset.univ (d i) t
  refine ⟨W', g', hx', fun j => ∑ i, c i * resR R (g' ≫ g) (d i j), ?_⟩
  simp only [hc, hres, Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem epi_freeToOver_res {U V : Opens X} (f : V ⟶ U) {ι : Type u} [Fintype ι]
    (s : ι → ToType (M.val.obj (op U))) [Epi (freeToOver M s)] :
    Epi (freeToOver M (fun j => res M f (s j))) := by
  classical
  apply epi_freeToOver_of_section_combinations M f (s := s)
  intro i
  refine ⟨fun j => if j = i then 1 else 0, ?_⟩
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem exists_glue_sections {U V : Opens X}
    (s : ToType (M.val.obj (op U))) (t : ToType (M.val.obj (op V)))
    (hst : res M (homOfLE inf_le_left : U ⊓ V ⟶ U) s =
      res M (homOfLE inf_le_right : U ⊓ V ⟶ V) t) :
    ∃ z : ToType (M.val.obj (op (U ⊔ V))),
      res M (homOfLE le_sup_left : U ⟶ U ⊔ V) z = s ∧
      res M (homOfLE le_sup_right : V ⟶ U ⊔ V) z = t := by
  let F₀ : Sheaf (Opens.grothendieckTopology (X : Type u)) AddCommGrpCat.{u} :=
    (SheafOfModules.toSheaf.{u} R).obj M
  let F : X.Sheaf (Type u) := (sheafCompose _ (forget AddCommGrpCat.{u})).obj F₀
  let s' : PUnit.{u + 1} ⟶ F.obj.obj (op U) := TypeCat.ofHom (fun _ => s)
  let t' : PUnit.{u + 1} ⟶ F.obj.obj (op V) := TypeCat.ofHom (fun _ => t)
  obtain ⟨z, hzU, hzV⟩ := PullbackCone.IsLimit.lift' (F.isLimitPullbackCone U V) s' t' (by
    ext
    exact hst)
  exact ⟨z PUnit.unit, ConcreteCategory.congr_hom hzU PUnit.unit,
    ConcreteCategory.congr_hom hzV PUnit.unit⟩

/-- Equal restrictions of generating rows glue to a generating row on the
union of the opens. -/
theorem exists_generating_row_sup {U V : Opens X} {ι : Type u} [Fintype ι]
    (s : ι → ToType (M.val.obj (op U))) (t : ι → ToType (M.val.obj (op V)))
    [Epi (freeToOver M s)] [Epi (freeToOver M t)]
    (hst : ∀ i, res M (homOfLE inf_le_left : U ⊓ V ⟶ U) (s i) =
      res M (homOfLE inf_le_right : U ⊓ V ⟶ V) (t i)) :
    ∃ z : ι → ToType (M.val.obj (op (U ⊔ V))), Epi (freeToOver M z) ∧
      ∀ i, res M (homOfLE le_sup_left : U ⟶ U ⊔ V) (z i) = s i ∧
        res M (homOfLE le_sup_right : V ⟶ U ⊔ V) (z i) = t i := by
  choose z hz using fun i => exists_glue_sections M (s i) (t i) (hst i)
  refine ⟨z, epi_freeToOver M z ?_, hz⟩
  intro W f w x hx
  have localSpan (D : Opens X) (j : D ⟶ U ⊔ V) (hxD : x ∈ D)
      [Epi (freeToOver M (fun i => res M j (z i)))] :
      ∃ (W' : Opens X) (g : W' ⟶ W), x ∈ W' ∧
        ∃ c : ι → ToType (R.obj.obj (op W')),
          res M g w = ∑ i, c i • res M (g ≫ f) (z i) := by
    obtain ⟨W', g, hx', c, hc⟩ := generates_of_epi M (fun i => res M j (z i))
      (homOfLE inf_le_right : W ⊓ D ⟶ D) (res M (homOfLE inf_le_left) w)
      x (show x ∈ W ⊓ D from ⟨hx, hxD⟩)
    refine ⟨W', g ≫ homOfLE inf_le_left, hx', c, ?_⟩
    let left : W ⊓ D ⟶ W := homOfLE inf_le_left
    let right : W ⊓ D ⟶ D := homOfLE inf_le_right
    change res M g (res M left w) = ∑ i, c i • res M (g ≫ right) (res M j (z i)) at hc
    calc
      res M (g ≫ left) w = res M g (res M left w) := (res_res M left g w).symm
      _ = ∑ i, c i • res M (g ≫ right) (res M j (z i)) := hc
      _ = ∑ i, c i • res M ((g ≫ left) ≫ f) (z i) := by
        refine Finset.sum_congr rfl fun i _ => congrArg (c i • ·) ?_
        exact (res_res M j (g ≫ right) (z i)).trans
          (congrArg (fun k => res M k (z i)) (Subsingleton.elim _ _))
  have hxUV : x ∈ U ⊔ V := leOfHom f hx
  rcases (show x ∈ U ∨ x ∈ V from hxUV) with hxU | hxV
  · have : Epi (freeToOver M (fun i => res M (homOfLE le_sup_left : U ⟶ U ⊔ V) (z i))) := by
      simpa only [funext fun i => (hz i).1] using (inferInstance : Epi (freeToOver M s))
    exact localSpan U (homOfLE le_sup_left) hxU
  · have : Epi (freeToOver M (fun i => res M (homOfLE le_sup_right : V ⟶ U ⊔ V) (z i))) := by
      simpa only [funext fun i => (hz i).2] using (inferInstance : Epi (freeToOver M t))
    exact localSpan V (homOfLE le_sup_right) hxV

end Langlands.Cohomology
