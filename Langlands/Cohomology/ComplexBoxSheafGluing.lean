import Langlands.AlgebraicGeometry.CoherentSheaves.ModuleRowCombination
import Langlands.Analysis.SeveralComplex.ComplexBoxCoordinates
import Langlands.Cohomology.AnalyticSectionCoordinates
import Langlands.Cohomology.FiniteGeneratorsNear
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFreeRank

/-! # Gluing finite generating rows across a complex box face -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace Topology
open Langlands.AlgebraicGeometry.CoherentSheaves Langlands.Analysis.SeveralComplex
open Stacks.SheafOfModules

namespace Langlands.Cohomology

variable {X : TopCat.{0}}
variable {O : Sheaf (Opens.grothendieckTopology (X : Type)) CommRingCat.{0}}
variable (M : SheafOfModules.{0} (LocallyFreeRank.toRingSheaf X O))

local notation "R" => LocallyFreeRank.toRingSheaf X O

local instance (U : Opens X) : Module (O.obj.obj (op U)) (ToType (M.val.obj (op U))) :=
  inferInstanceAs (Module (ToType ((R).obj.obj (op U))) (ToType (M.val.obj (op U))))

/-- Restricting a finite linear combination restricts both its sections and its coefficients. -/
theorem res_moduleRowMul {U V : Opens X} (f : V ⟶ U)
    {m n : Type} [Fintype m] (u : m → ToType (M.val.obj (op U)))
    (A : Matrix m n (O.obj.obj (op U))) :
    (fun j => res M f (moduleRowMul u A j)) =
      moduleRowMul (fun i => res M f (u i)) (A.map (O.obj.map f.op)) := by
  funext j
  exact res_sum_smul M f Finset.univ (fun i => A i j) u

private theorem restrict_twice {U V W : Opens X} (hle : V ≤ U) (hWV : W ≤ V)
    (s : ToType (M.val.obj (op U))) :
    res M (homOfLE hWV) (res M (homOfLE hle) s) =
      res M (homOfLE (hWV.trans hle)) s := by
  exact (res_res M (homOfLE hle) (homOfLE hWV) s).trans
    (congrArg (fun f => res M f s) (Subsingleton.elim _ _))

private theorem epi_freeToOver_rowMul {U : Opens X}
    {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (u : m → ToType (M.val.obj (op U))) [Epi (freeToOver M u)]
    (v : n → ToType (M.val.obj (op U))) (hv : ∀ i, ∃ j, v j = u i)
    {A : Matrix n n (O.obj.obj (op U))} (hA : IsUnit A) :
    Epi (freeToOver M (moduleRowMul v A)) := by
  apply epi_freeToOver_of_section_combinations M (𝟙 U) (s := u)
  intro i
  obtain ⟨j, hj⟩ := hv i
  refine ⟨fun k => Ring.inverse A k j, ?_⟩
  rw [res_id, ← hj]
  exact (congrFun (moduleRowMul_inverse v hA) j).symm

variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : X → ι → ℂ}

/-- Two generating rows on neighborhoods of the closed slices of a box
glue after shrinking, provided each row is a combination of the other
over an open neighborhood of the common face. -/
theorem hasFiniteGeneratorsNear_of_box_relations (C : AnalyticSectionCoordinates O e)
    {a b : (ι ⊕ ι) → ℝ} (hab : a ≤ b) (i : ι ⊕ ι) {l t r : ℝ} {U V W : Opens X}
    (hleft : e ⁻¹' complexBoxSlice a b i l t ⊆ (U : Set X))
    (hright : e ⁻¹' complexBoxSlice a b i t r ⊆ (V : Set X))
    (hface : complexBoxSlice a b i t t ⊆ e '' (W : Set X))
    (hWU : W ≤ U) (hWV : W ≤ V)
    {m n : Type} [Fintype m] [Fintype n]
    (u : m → ToType (M.val.obj (op U))) (v : n → ToType (M.val.obj (op V)))
    [Epi (freeToOver M u)] [Epi (freeToOver M v)]
    (A : Matrix m n (O.obj.obj (op W))) (B : Matrix n m (O.obj.obj (op W)))
    (hA : moduleRowMul (fun j => res M (homOfLE hWU) (u j)) A =
      fun j => res M (homOfLE hWV) (v j))
    (hB : moduleRowMul (fun j => res M (homOfLE hWV) (v j)) B =
      fun j => res M (homOfLE hWU) (u j)) :
    HasFiniteGeneratorsNear M
      ((e ⁻¹' complexBoxSlice a b i l t) ∪ (e ⁻¹' complexBoxSlice a b i t r)) := by
  classical
  obtain ⟨A₀, hA₀, hAe⟩ := C.exists_analyticMatrix A
  obtain ⟨B₀, hB₀, hBe⟩ := C.exists_analyticMatrix B
  obtain ⟨L, T, hL, hT, hKL, hKT, hLT, P₀, Q₀, hP₀, hQ₀, hPunit, hQunit, hfac⟩ :=
    exists_block_matrix_split_near_complexBox_face hab i
      (C.isOpenEmbedding.isOpenMap _ W.isOpen) hface (l := l) (r := r) hA₀ hB₀
  let U' : Opens X := U ⊓ ⟨e ⁻¹' L, hL.preimage C.isOpenEmbedding.continuous⟩
  let V' : Opens X := V ⊓ ⟨e ⁻¹' T, hT.preimage C.isOpenEmbedding.continuous⟩
  let D := U' ⊓ V'
  have hU'U : U' ≤ U := inf_le_left
  have hV'V : V' ≤ V := inf_le_left
  have hDU' : D ≤ U' := inf_le_left
  have hDV' : D ≤ V' := inf_le_right
  have hLU : e '' (U' : Set X) ⊆ L := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hTV : e '' (V' : Set X) ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hDW : D ≤ W := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hLT ⟨hx.1.2, hx.2.2⟩
    exact C.isOpenEmbedding.injective heq ▸ hy
  obtain ⟨P, hP, hPe⟩ := C.exists_isUnit_matrix (fun j k => (hP₀ j k).mono hLU)
    (fun x => hPunit _ (hLU ⟨x, x.2, rfl⟩))
  obtain ⟨Q, hQ, hQe⟩ := C.exists_isUnit_matrix (fun j k => (hQ₀ j k).mono hTV)
    (fun x => hQunit _ (hTV ⟨x, x.2, rfl⟩))
  let A' := A.map (O.obj.map (homOfLE hDW).op)
  let B' := B.map (O.obj.map (homOfLE hDW).op)
  let P' := P.map (O.obj.map (homOfLE hDU').op)
  let Q' := Q.map (O.obj.map (homOfLE hDV').op)
  have eval_res {k j : Type} {S : Opens X} (hle : D ≤ S)
      (Z : Matrix k j (O.obj.obj (op S))) (x : D) :
      (Z.map (O.obj.map (homOfLE hle).op)).map (C.atPoint x) =
        Z.map (C.atPoint (⟨x, hle x.2⟩ : S)) :=
    Matrix.ext fun k j => C.eval_res hle (Z k j) x
  have hfac' : (Matrix.fromBlocks 1 A' 0 1 * Matrix.fromBlocks 1 0 (-B') 1) * Q' = P' := by
    apply C.matrix_ext
    intro x
    let f := C.atPoint x
    change ((Matrix.fromBlocks 1 A' 0 1 * Matrix.fromBlocks 1 0 (-B') 1) * Q').map f = P'.map f
    have hneg : (-B').map f = -(B'.map f) := Matrix.ext fun j k => map_neg f (B' j k)
    have hAe' : A'.map f = A₀ (e x) := (eval_res hDW A x).trans (hAe _).symm
    have hBe' : B'.map f = B₀ (e x) := (eval_res hDW B x).trans (hBe _).symm
    have hPe' : P'.map f = P₀ (e x) := (eval_res hDU' P x).trans (hPe _)
    have hQe' : Q'.map f = Q₀ (e x) := (eval_res hDV' Q x).trans (hQe _)
    simp only [Matrix.map_mul, Matrix.fromBlocks_map, Matrix.map_one f (map_zero f) (map_one f),
      Matrix.map_zero f (map_zero f), hneg, hAe', hBe', hPe', hQe']
    exact hfac _ ⟨x.2.1.2, x.2.2.2⟩
  let uD (j : m) := res M (homOfLE (hDW.trans hWU)) (u j)
  let vD (j : n) := res M (homOfLE (hDW.trans hWV)) (v j)
  have hA' : moduleRowMul uD A' = vD := by
    have h := congrArg (fun s j => res M (homOfLE hDW) (s j)) hA
    rw [res_moduleRowMul] at h
    simpa only [restrict_twice] using h
  have hB' : moduleRowMul vD B' = uD := by
    have h := congrArg (fun s j => res M (homOfLE hDW) (s j)) hB
    rw [res_moduleRowMul] at h
    simpa only [restrict_twice] using h
  let u' (j : m) := res M (homOfLE hU'U) (u j)
  let v' (j : n) := res M (homOfLE hV'V) (v j)
  have : Epi (freeToOver M u') := epi_freeToOver_res M (homOfLE hU'U) u
  have : Epi (freeToOver M v') := epi_freeToOver_res M (homOfLE hV'V) v
  let zU := moduleRowMul (Sum.elim u' 0) P
  let zV := moduleRowMul (Sum.elim 0 v') Q
  have : Epi (freeToOver M zU) :=
    epi_freeToOver_rowMul M u' (Sum.elim u' 0) (fun j => ⟨.inl j, rfl⟩) hP
  have : Epi (freeToOver M zV) :=
    epi_freeToOver_rowMul M v' (Sum.elim 0 v') (fun j => ⟨.inr j, rfl⟩) hQ
  have hpadU : (fun j : m ⊕ n => res M (homOfLE hDU') (Sum.elim u' 0 j)) =
      Sum.elim uD 0 := by
    funext j
    cases j with
    | inl j =>
      exact (restrict_twice M hU'U hDU' (u j)).trans
        (congrArg (fun f => res M f (u j)) (Subsingleton.elim _ _))
    | inr j => exact res_zero M (homOfLE hDU')
  have hpadV : (fun j : m ⊕ n => res M (homOfLE hDV') (Sum.elim 0 v' j)) =
      Sum.elim (0 : m → ToType (M.val.obj (op D))) vD := by
    funext j
    cases j with
    | inl j => exact res_zero M (homOfLE hDV')
    | inr j =>
      exact (restrict_twice M hV'V hDV' (v j)).trans
        (congrArg (fun f => res M f (v j)) (Subsingleton.elim _ _))
  have hglue : (fun j => res M (homOfLE hDU') (zU j)) =
      fun j => res M (homOfLE hDV') (zV j) := by
    dsimp only [zU, zV]
    rw [res_moduleRowMul, res_moduleRowMul, hpadU, hpadV]
    exact moduleRowMul_block_glue hA' hB' hfac'
  obtain ⟨z, hepi, _⟩ := exists_generating_row_sup M zU zV (congrFun hglue)
  refine ⟨U' ⊔ V', union_subset ?_ ?_, m ⊕ n, inferInstance, z, hepi⟩
  · exact (show e ⁻¹' complexBoxSlice a b i l t ⊆ (U' : Set X) from
      fun _ hx => ⟨hleft hx, hKL hx⟩).trans le_sup_left
  · exact (show e ⁻¹' complexBoxSlice a b i t r ⊆ (V' : Set X) from
      fun _ hx => ⟨hright hx, hKT hx⟩).trans le_sup_right

/-- A section expressed on the overlap in generators defined near both
slices splits into the difference of two sections after shrinking. -/
theorem exists_sections_sub_of_box_combination (C : AnalyticSectionCoordinates O e)
    {a b : (ι ⊕ ι) → ℝ} (hab : a ≤ b) (i : ι ⊕ ι) {l t r : ℝ} {G W : Opens X}
    (hleft : e ⁻¹' complexBoxSlice a b i l t ⊆ (G : Set X))
    (hright : e ⁻¹' complexBoxSlice a b i t r ⊆ (G : Set X))
    (hface : complexBoxSlice a b i t t ⊆ e '' (W : Set X)) (hWG : W ≤ G)
    {m : Type} [Fintype m] (u : m → ToType (M.val.obj (op G)))
    (s : ToType (M.val.obj (op W))) (c : m → O.obj.obj (op W))
    (hs : s = ∑ j, c j • res M (homOfLE hWG) (u j)) :
    ∃ (U V : Opens X), e ⁻¹' complexBoxSlice a b i l t ⊆ (U : Set X) ∧
      e ⁻¹' complexBoxSlice a b i t r ⊆ (V : Set X) ∧ ∃ hUV : U ⊓ V ≤ W,
      ∃ (x : ToType (M.val.obj (op U))) (y : ToType (M.val.obj (op V))),
        res M (homOfLE inf_le_left : U ⊓ V ⟶ U) x -
          res M (homOfLE inf_le_right : U ⊓ V ⟶ V) y = res M (homOfLE hUV) s := by
  classical
  choose f hf he using fun j => C.exists_analytic (c j)
  obtain ⟨L, T, hL, hT, hKL, hKT, hLT, g₁, g₂, hg₁, hg₂, heq⟩ :=
    exists_cauchy_split_family_near_complexBox_face hab i
      (C.isOpenEmbedding.isOpenMap _ W.isOpen) hface (l := l) (r := r) hf
  let U : Opens X := G ⊓ ⟨e ⁻¹' L, hL.preimage C.isOpenEmbedding.continuous⟩
  let V : Opens X := G ⊓ ⟨e ⁻¹' T, hT.preimage C.isOpenEmbedding.continuous⟩
  let D := U ⊓ V
  have hUG : U ≤ G := inf_le_left
  have hVG : V ≤ G := inf_le_left
  have hDU : D ≤ U := inf_le_left
  have hDV : D ≤ V := inf_le_right
  have hLU : e '' (U : Set X) ⊆ L := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hTV : e '' (V : Set X) ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have hDW : D ≤ W := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hLT ⟨hx.1.2, hx.2.2⟩
    exact C.isOpenEmbedding.injective heq ▸ hy
  choose c₁ hc₁ using fun j => C.exists_section ((hg₁ j).mono hLU)
  choose c₂ hc₂ using fun j => C.exists_section ((hg₂ j).mono hTV)
  let u₁ (j : m) := res M (homOfLE hUG) (u j)
  let u₂ (j : m) := res M (homOfLE hVG) (u j)
  let uD (j : m) := res M (homOfLE (hDW.trans hWG)) (u j)
  let x₁ := ∑ j, c₁ j • u₁ j
  let x₂ := ∑ j, c₂ j • u₂ j
  have res_u₁ (j : m) : res M (homOfLE hDU) (u₁ j) = uD j :=
    (restrict_twice M hUG hDU (u j)).trans
      (congrArg (fun h => res M h (u j)) (Subsingleton.elim _ _))
  have res_u₂ (j : m) : res M (homOfLE hDV) (u₂ j) = uD j :=
    (restrict_twice M hVG hDV (u j)).trans
      (congrArg (fun h => res M h (u j)) (Subsingleton.elim _ _))
  have coeff (j : m) : resR R (homOfLE hDU) (c₁ j) - resR R (homOfLE hDV) (c₂ j) =
      resR R (homOfLE hDW) (c j) := by
    apply C.eval_injective D
    funext p
    change C.atPoint p (O.obj.map (homOfLE hDU).op (c₁ j) -
        O.obj.map (homOfLE hDV).op (c₂ j)) =
      C.atPoint p (O.obj.map (homOfLE hDW).op (c j))
    rw [map_sub]
    change C.eval D (O.obj.map (homOfLE hDU).op (c₁ j)) p -
        C.eval D (O.obj.map (homOfLE hDV).op (c₂ j)) p =
      C.eval D (O.obj.map (homOfLE hDW).op (c j)) p
    rw [C.eval_res, C.eval_res, C.eval_res, hc₁, hc₂, ← he]
    exact (heq j ⟨p.2.1.2, p.2.2.2⟩).symm
  refine ⟨U, V, fun _ hx => ⟨hleft hx, hKL hx⟩, fun _ hx => ⟨hright hx, hKT hx⟩, hDW, x₁, x₂, ?_⟩
  change res M (homOfLE hDU) x₁ - res M (homOfLE hDV) x₂ = res M (homOfLE hDW) s
  have hx₁ := res_sum_smul M (homOfLE hDU) Finset.univ c₁ u₁
  have hx₂ := res_sum_smul M (homOfLE hDV) Finset.univ c₂ u₂
  have hx := (congrArg (res M (homOfLE hDW)) hs).trans
    (res_sum_smul M (homOfLE hDW) Finset.univ c (fun j => res M (homOfLE hWG) (u j)))
  change res M (homOfLE hDU) x₁ = _ at hx₁
  change res M (homOfLE hDV) x₂ = _ at hx₂
  rw [hx₁, hx₂, hx, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [res_u₁, res_u₂, ← sub_smul, coeff, restrict_twice]

end Langlands.Cohomology
