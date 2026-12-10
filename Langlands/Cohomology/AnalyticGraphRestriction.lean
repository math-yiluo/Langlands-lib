import Langlands.Analysis.SeveralComplex.AnalyticGraphDivision
import Langlands.Cohomology.AnalyticSectionCoordinates
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyFreeRank
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkFreeCover

/-! # Restriction and extension of analytic functions along a graph -/

noncomputable section

open CategoryTheory Filter Opposite Set TopologicalSpace
open Stacks.SheafOfModules
open scoped Topology

namespace Langlands.Cohomology

/-- In the given coordinates, the continuous map is the graph of an analytic
tuple. The linear coordinates identify the ambient affine space with the
product of the base and vertical coordinate spaces. -/
structure AnalyticGraph {X Y : TopCat.{0}} {ι κ η : Type}
    [Fintype ι] [Fintype κ] [Fintype η] (e : X → ι → ℂ) (d : Y → η → ℂ) where
  map : X ⟶ Y
  coordinates : (η → ℂ) ≃L[ℂ] ((ι → ℂ) × (κ → ℂ))
  functions : (ι → ℂ) → κ → ℂ
  analyticAt_functions (x : X) : AnalyticAt ℂ functions (e x)
  coordinates_apply (x : X) : coordinates (d (map x)) = (e x, functions (e x))

namespace AnalyticGraph

variable {X Y : TopCat.{0}} {ι κ η : Type} [Fintype ι] [Fintype κ] [Fintype η]
  {e : X → ι → ℂ} {d : Y → η → ℂ}
  {O : Sheaf (Opens.grothendieckTopology (X : Type)) CommRingCat.{0}}
  {A : Sheaf (Opens.grothendieckTopology (Y : Type)) CommRingCat.{0}}
  (G : AnalyticGraph (κ := κ) e d)
  (C : AnalyticSectionCoordinates O e) (D : AnalyticSectionCoordinates A d)

local notation "R" => LocallyFreeRank.toRingSheaf X O
local notation "S" => LocallyFreeRank.toRingSheaf Y A

/-- The horizontal projection in affine coordinates. -/
def base : (η → ℂ) →L[ℂ] (ι → ℂ) :=
  (ContinuousLinearMap.fst ℂ _ _).comp G.coordinates.toContinuousLinearMap

@[simp] theorem base_apply_map (x : X) : G.base (d (G.map x)) = e x := by
  change (G.coordinates (d (G.map x))).1 = e x
  rw [G.coordinates_apply]

private def graphInCoordinates (z : ι → ℂ) : η → ℂ :=
  G.coordinates.symm (z, G.functions z)

private theorem graphInCoordinates_apply (x : X) : G.graphInCoordinates (e x) = d (G.map x) := by
  rw [graphInCoordinates, ← G.coordinates_apply, G.coordinates.symm_apply_apply]

private theorem analyticAt_graphInCoordinates (x : X) :
    AnalyticAt ℂ G.graphInCoordinates (e x) := by
  have h : AnalyticAt ℂ (fun z : ι → ℂ => (z, G.functions z)) (e x) :=
    analyticAt_id.prod (G.analyticAt_functions x)
  exact AnalyticAt.comp (f := fun z : ι → ℂ => (z, G.functions z))
    (G.coordinates.symm.toContinuousLinearMap.analyticAt (e x, G.functions (e x))) h

/-- The inverse image of an ambient open under the graph map. -/
abbrev preimage (U : Opens Y) : Opens X := (Opens.map G.map).obj U

private theorem exists_restrictSection (U : Opens Y) (s : A.obj.obj (op U)) :
    ∃ t : O.obj.obj (op (G.preimage U)),
      ∀ x : G.preimage U, C.eval _ t x = D.eval U s ⟨G.map x, x.2⟩ := by
  obtain ⟨g, hg, hs⟩ := D.exists_analytic s
  have ha : AnalyticOnNhd ℂ (g ∘ G.graphInCoordinates) (e '' (G.preimage U : Set X)) := by
    rintro _ ⟨x, hx, rfl⟩
    have h := hg (d (G.map x)) ⟨G.map x, hx, rfl⟩
    rw [← G.graphInCoordinates_apply x] at h
    exact h.comp (G.analyticAt_graphInCoordinates x)
  obtain ⟨t, ht⟩ := C.exists_section ha
  exact ⟨t, fun x => (ht x).trans (by simpa only [Function.comp_apply,
    G.graphInCoordinates_apply] using hs ⟨G.map x, x.2⟩)⟩

/-- Restriction of scalar sections to the graph. -/
def restrictSection (U : Opens Y) : A.obj.obj (op U) →+* O.obj.obj (op (G.preimage U)) where
  toFun s := (G.exists_restrictSection C D U s).choose
  map_one' := C.eval_injective _ (funext fun x => by
    rw [(G.exists_restrictSection C D U 1).choose_spec x, map_one, map_one]
    rfl)
  map_mul' s t := C.eval_injective _ (funext fun x => by
    rw [(G.exists_restrictSection C D U (s * t)).choose_spec x, map_mul, map_mul,
      Pi.mul_apply, Pi.mul_apply, (G.exists_restrictSection C D U s).choose_spec x,
      (G.exists_restrictSection C D U t).choose_spec x])
  map_zero' := C.eval_injective _ (funext fun x => by
    rw [(G.exists_restrictSection C D U 0).choose_spec x, map_zero, map_zero]
    rfl)
  map_add' s t := C.eval_injective _ (funext fun x => by
    rw [(G.exists_restrictSection C D U (s + t)).choose_spec x, map_add, map_add,
      Pi.add_apply, Pi.add_apply, (G.exists_restrictSection C D U s).choose_spec x,
      (G.exists_restrictSection C D U t).choose_spec x])

@[simp] theorem eval_restrictSection (U : Opens Y) (s : A.obj.obj (op U)) (x : G.preimage U) :
    C.eval _ (G.restrictSection C D U s) x = D.eval U s ⟨G.map x, x.2⟩ :=
  (G.exists_restrictSection C D U s).choose_spec x

set_option backward.isDefEq.respectTransparency false in
theorem restrictSection_res {U V : Opens Y} (h : V ⟶ U) (s : A.obj.obj (op U)) :
    G.restrictSection C D V (resR S h s) =
      resR R ((Opens.map G.map).map h) (G.restrictSection C D U s) := by
  apply C.eval_injective _
  funext x
  calc
    _ = D.eval V (resR S h s) ⟨G.map x, x.2⟩ := G.eval_restrictSection C D V _ x
    _ = D.eval U s ⟨G.map x, leOfHom h x.2⟩ := D.eval_res (leOfHom h) s _
    _ = C.eval _ (G.restrictSection C D U s)
        ⟨x, leOfHom ((Opens.map G.map).map h) x.2⟩ :=
      (G.eval_restrictSection C D U s ⟨x, leOfHom ((Opens.map G.map).map h) x.2⟩).symm
    _ = _ := (C.eval_res (leOfHom ((Opens.map G.map).map h)) _ x).symm

/-- The morphism from the ambient ring sheaf to the direct image of the
source ring sheaf. -/
def ringHom : S ⟶ (TopCat.Sheaf.pushforward RingCat G.map).obj R :=
  ⟨{ app U := RingCat.ofHom (G.restrictSection C D U.unop)
     naturality U V h := by
       ext s
       exact G.restrictSection_res C D h.unop s }⟩

theorem restrictSection_ofComplex (U : Opens Y) (c : ℂ) :
    G.restrictSection C D U (D.ofComplex U c) = C.ofComplex (G.preimage U) c := by
  apply C.eval_injective _
  funext x
  rw [G.eval_restrictSection C D, D.eval_ofComplex, C.eval_ofComplex]

/-- The ambient open lying over a source open under the horizontal
projection. Its inverse image on the graph is precisely the source open. -/
def cylinder (V : Opens X) : Opens Y :=
  ⟨(G.base ∘ d) ⁻¹' (e '' (V : Set X)),
    (C.isOpenEmbedding.isOpenMap _ V.isOpen).preimage
      (G.base.continuous.comp D.isOpenEmbedding.continuous)⟩

@[simp] theorem preimage_cylinder (V : Opens X) : G.preimage (G.cylinder C D V) = V := by
  ext x
  change G.base (d (G.map x)) ∈ e '' (V : Set X) ↔ x ∈ V
  rw [G.base_apply_map]
  exact C.isOpenEmbedding.injective.mem_set_image

private theorem exists_extendSection (V : Opens X) (s : O.obj.obj (op V)) :
    ∃ t : A.obj.obj (op (G.cylinder C D V)), ∀ (y : G.cylinder C D V) (x : V),
      G.base (d y) = e x → D.eval _ t y = C.eval V s x := by
  obtain ⟨g, hg, hs⟩ := C.exists_analytic s
  have ha : AnalyticOnNhd ℂ (g ∘ G.base) (d '' (G.cylinder C D V : Set Y)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hg (G.base (d y)) hy).comp (G.base.analyticAt (d y))
  obtain ⟨t, ht⟩ := D.exists_section ha
  exact ⟨t, fun y x h => (ht y).trans (by rw [Function.comp_apply, h, hs])⟩

/-- Extend a scalar section to the cylinder over its domain by the
horizontal projection. -/
def extendSection (V : Opens X) (s : O.obj.obj (op V)) : A.obj.obj (op (G.cylinder C D V)) :=
  (G.exists_extendSection C D V s).choose

theorem eval_extendSection (V : Opens X) (s : O.obj.obj (op V))
    (y : G.cylinder C D V) (x : V) (h : G.base (d y) = e x) :
    D.eval _ (G.extendSection C D V s) y = C.eval V s x :=
  (G.exists_extendSection C D V s).choose_spec y x h

/-- A source open contained in the inverse image of `U` is the inverse
image of the intersection of `U` with its cylinder. -/
def liftOpen {U : Opens Y} (V : Opens X) : Opens Y := U ⊓ G.cylinder C D V

theorem liftOpen_le {U : Opens Y} (V : Opens X) : G.liftOpen C D (U := U) V ≤ U := inf_le_left

theorem preimage_liftOpen {U : Opens Y} {V : Opens X} (h : V ≤ G.preimage U) :
    G.preimage (G.liftOpen C D (U := U) V) = V := by
  change G.preimage U ⊓ G.preimage (G.cylinder C D V) = V
  rw [G.preimage_cylinder C D, inf_eq_right.mpr h]

/-- On any ambient open whose horizontal projection lands in `V`, a
section on `V` extends by projection. -/
def extendTo {W : Opens Y} {V : Opens X} (h : W ≤ G.cylinder C D V)
    (s : O.obj.obj (op V)) : A.obj.obj (op W) :=
  resR S (homOfLE h) (G.extendSection C D V s)

set_option backward.isDefEq.respectTransparency false in
theorem restrictSection_extendTo {W : Opens Y} {V : Opens X} (h : W ≤ G.cylinder C D V)
    (hv : G.preimage W ≤ V) (s : O.obj.obj (op V)) :
    G.restrictSection C D W (G.extendTo C D h s) = resR R (homOfLE hv) s := by
  apply C.eval_injective _
  funext x
  calc
    _ = D.eval W (G.extendTo C D h s) ⟨G.map x, x.2⟩ := G.eval_restrictSection C D W _ x
    _ = D.eval _ (G.extendSection C D V s) ⟨G.map x, h x.2⟩ :=
      D.eval_res h _ ⟨G.map x, x.2⟩
    _ = C.eval V s ⟨x, hv x.2⟩ := G.eval_extendSection C D V s _ _ (G.base_apply_map x)
    _ = _ := (C.eval_res hv s x).symm

private def verticalDifference (j : κ) (z : η → ℂ) : ℂ :=
  (G.coordinates z).2 j - G.functions (G.base z) j

private theorem analyticOnNhd_verticalDifference (j : κ) :
    AnalyticOnNhd ℂ (G.verticalDifference j) (d '' (G.cylinder C D ⊤ : Set Y)) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, _, hx⟩ := hy
  change e x = G.base (d y) at hx
  let coordinate : (κ → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  let vertical : (η → ℂ) →L[ℂ] ℂ :=
    coordinate.comp
      ((ContinuousLinearMap.snd ℂ _ _).comp G.coordinates.toContinuousLinearMap)
  have hf : AnalyticAt ℂ G.functions (G.base (d y)) := hx ▸ G.analyticAt_functions x
  have hfj : AnalyticAt ℂ (fun z => G.functions (G.base z) j) (d y) := by
    have h := hf.comp (G.base.analyticAt (d y))
    exact AnalyticAt.comp (f := G.functions ∘ G.base)
      (coordinate.analyticAt (G.functions (G.base (d y)))) h
  exact (vertical.analyticAt (d y)).sub hfj

/-- The vertical coordinate differences, on the cylinder over the base
of the graph. -/
def equations (j : κ) : A.obj.obj (op (G.cylinder C D ⊤)) :=
  (D.exists_section (G.analyticOnNhd_verticalDifference C D j)).choose

theorem eval_equations (j : κ) (y : G.cylinder C D ⊤) :
    D.eval _ (G.equations C D j) y = G.verticalDifference j (d y) :=
  (D.exists_section (G.analyticOnNhd_verticalDifference C D j)).choose_spec y

set_option backward.isDefEq.respectTransparency false in
/-- The vertical equations restrict to zero on the graph. -/
theorem restrictSection_equations {U : Opens Y} (h : U ≤ G.cylinder C D ⊤) (j : κ) :
    G.restrictSection C D U (resR S (homOfLE h) (G.equations C D j)) = 0 := by
  apply C.eval_injective _
  funext x
  calc
    _ = D.eval U (resR S (homOfLE h) (G.equations C D j)) ⟨G.map x, x.2⟩ :=
      G.eval_restrictSection C D U _ x
    _ = D.eval _ (G.equations C D j) ⟨G.map x, h x.2⟩ := D.eval_res h _ ⟨G.map x, x.2⟩
    _ = _ := by
      rw [G.eval_equations C D, verticalDifference, G.coordinates_apply, G.base_apply_map, map_zero]
      exact sub_self _

set_option backward.isDefEq.respectTransparency false in
/-- Each section that vanishes on the graph is locally a combination of
the vertical equations near every point of the graph. -/
theorem exists_equationCombination {U : Opens Y} (s : A.obj.obj (op U))
    (hs : G.restrictSection C D U s = 0) (x : G.preimage U) :
    ∃ (W : Opens Y) (hWU : W ≤ U) (hWC : W ≤ G.cylinder C D ⊤), G.map x ∈ W ∧
      ∃ c : κ → ToType ((S).obj.obj (op W)), resR S (homOfLE hWU) s =
        ∑ j, c j * resR S (homOfLE hWC) (G.equations C D j) := by
  classical
  obtain ⟨g, hg, heg⟩ := D.exists_analytic s
  let p := (e x, G.functions (e x))
  have hp : G.coordinates (d (G.map x)) = p := G.coordinates_apply x
  have ha : AnalyticAt ℂ (g ∘ G.coordinates.symm) p := by
    have h := hg (d (G.map x)) ⟨G.map x, x.2, rfl⟩
    rw [← G.coordinates.symm_apply_apply (d (G.map x)), hp] at h
    exact h.comp (G.coordinates.symm.toContinuousLinearMap.analyticAt p)
  obtain ⟨c, hc, heq⟩ :=
    Langlands.Analysis.SeveralComplex.exists_analytic_graph_difference_factors
      (G.analyticAt_functions x) ha
  have ht : Tendsto (fun y : Y => G.coordinates (d y)) (𝓝 (G.map x)) (𝓝 p) := by
    rw [← hp]
    exact (G.coordinates.continuous.comp D.isOpenEmbedding.continuous).continuousAt.tendsto
  have hca : ∀ᶠ z in 𝓝 p, ∀ j, AnalyticAt ℂ (c j) z :=
    (Filter.eventually_all_finite (finite_univ (α := κ))).mpr
      (fun j _ => (hc j).eventually_analyticAt) |>.mono (fun _ h j => h j (mem_univ j))
  obtain ⟨N, hN, hNo, hxN⟩ := eventually_nhds_iff.mp (ht.eventually (heq.and hca))
  let W := (G.liftOpen C D (U := U) (G.preimage U)) ⊓ (⟨N, hNo⟩ : Opens Y)
  have hWU : W ≤ U := inf_le_left.trans inf_le_left
  have hproj : W ≤ G.cylinder C D (G.preimage U) := inf_le_left.trans inf_le_right
  have hWC : W ≤ G.cylinder C D ⊤ := fun y hy => by
    obtain ⟨z, _, hz⟩ := hproj hy
    exact ⟨z, trivial, hz⟩
  have hxW : G.map x ∈ W := ⟨⟨x.2, x, x.2, (G.base_apply_map x).symm⟩, hxN⟩
  have hc' (j : κ) : AnalyticOnNhd ℂ (c j ∘ G.coordinates) (d '' (W : Set Y)) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ((hN y hy.2).2 j).comp (G.coordinates.toContinuousLinearMap.analyticAt (d y))
  choose b hb using fun j => D.exists_section (hc' j)
  refine ⟨W, hWU, hWC, hxW, b, D.eval_injective _ (funext fun y => ?_)⟩
  obtain ⟨z, hz, hez⟩ := hproj y.2
  have hz0 : g (G.graphInCoordinates (G.base (d y))) = 0 := by
    change e z = G.base (d y) at hez
    rw [← hez, G.graphInCoordinates_apply, heg ⟨G.map z, hz⟩,
      ← G.eval_restrictSection C D U s ⟨z, hz⟩, hs, map_zero]
    rfl
  have h := (hN y y.2.2).1
  change g (G.coordinates.symm (G.coordinates (d y))) -
      g (G.graphInCoordinates (G.base (d y))) =
    ∑ j, G.verticalDifference j (d y) * c j (G.coordinates (d y)) at h
  rw [G.coordinates.symm_apply_apply, hz0, sub_zero] at h
  calc
    _ = D.eval U s ⟨y, hWU y.2⟩ := D.eval_res hWU s y
    _ = g (d y) := (heg ⟨y, hWU y.2⟩).symm
    _ = _ := by
      rw [h, map_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, Pi.mul_apply, hb, Function.comp_apply,
        show D.eval W (resR S (homOfLE hWC) (G.equations C D j)) y =
          G.verticalDifference j (d y) from
        (D.eval_res hWC _ y).trans (G.eval_equations C D j ⟨y, hWC y.2⟩), mul_comm]

set_option backward.isDefEq.respectTransparency false in
/-- On the cylinder, the vertical equations locally generate the kernel
of restriction to the graph, including at points outside the graph. -/
theorem exists_equationCombination_at {U : Opens Y} (hUC : U ≤ G.cylinder C D ⊤)
    (s : A.obj.obj (op U)) (hs : G.restrictSection C D U s = 0) (y : U) :
    ∃ (W : Opens Y) (hWU : W ≤ U) (hWC : W ≤ G.cylinder C D ⊤), y.val ∈ W ∧
      ∃ c : κ → ToType ((S).obj.obj (op W)), resR S (homOfLE hWU) s =
        ∑ j, c j * resR S (homOfLE hWC) (G.equations C D j) := by
  classical
  by_cases hy : y.val ∈ range G.map
  · obtain ⟨x, hx⟩ := hy
    have hxU : x ∈ G.preimage U := by
      change G.map x ∈ U
      rw [hx]
      exact y.property
    simpa only [hx] using G.exists_equationCombination C D s hs ⟨x, hxU⟩
  have hne : ∃ j, G.verticalDifference j (d y) ≠ 0 := by
    by_contra! h
    obtain ⟨x, _, hx⟩ := hUC y.property
    change e x = G.base (d y) at hx
    refine hy ⟨x, D.isOpenEmbedding.injective (G.coordinates.injective ?_)⟩
    rw [G.coordinates_apply]
    refine Prod.ext hx (funext fun j => ?_)
    rw [hx]
    exact (sub_eq_zero.mp (h j)).symm
  obtain ⟨j, hj⟩ := hne
  have ha := G.analyticOnNhd_verticalDifference C D j
  have hay := ha (d y) ⟨y, hUC y.property, rfl⟩
  obtain ⟨N, hN, hNo, hyN⟩ := eventually_nhds_iff.mp
    (D.isOpenEmbedding.continuous.continuousAt.eventually (hay.continuousAt.eventually_ne hj))
  let W : Opens Y := U ⊓ ⟨N, hNo⟩
  have hWU : W ≤ U := inf_le_left
  have hWC := hWU.trans hUC
  have hb : AnalyticOnNhd ℂ (fun z => (G.verticalDifference j z)⁻¹) (d '' (W : Set Y)) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (ha _ ⟨z, hWC hz, rfl⟩).inv (hN z hz.2)
  obtain ⟨b, hb⟩ := D.exists_section hb
  let t : A.obj.obj (op W) := resR S (homOfLE hWU) s
  refine ⟨W, hWU, hWC, ⟨y.2, hyN⟩, fun k => if k = j then t * b else 0,
    D.eval_injective _ (funext fun z => ?_)⟩
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_mul, Pi.mul_apply]
  rw [hb, show D.eval W (resR S (homOfLE hWC) (G.equations C D j)) z =
    G.verticalDifference j (d z) from
      (D.eval_res hWC _ z).trans (G.eval_equations C D j ⟨z, hWC z.2⟩),
    mul_assoc, inv_mul_cancel₀ (hN z z.2.2), mul_one]

end AnalyticGraph

end Langlands.Cohomology
