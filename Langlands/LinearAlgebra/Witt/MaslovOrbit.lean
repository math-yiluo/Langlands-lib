import Langlands.LinearAlgebra.Witt.Maslov
import Langlands.LinearAlgebra.Symplectic

/-!
# Polygon, relative and graph indices

Fintzen–Kaletha, Appendix A.2–A.3. The graph index uses the sign in
Lemma A.3.3(2), with the negative form in the first coordinate.
-/

noncomputable section
namespace Langlands.Witt

open Langlands.LinearMap.BilinForm (isometryGroup)
open Langlands.SymmetricBilinear (orthogonalSum orthogonalSum_apply)

universe u

variable {k : Type u} [Field k] {V : Type u} [AddCommGroup V] [Module k V]
  {η : LinearMap.BilinForm k V} {L : Submodule k V}

/-- Image of a subspace under an isometry. -/
abbrev translate (g : isometryGroup η) (L : Submodule k V) : Submodule k V :=
  L.map g.val.toLinearMap

@[simp] theorem translate_one (η : LinearMap.BilinForm k V) (L : Submodule k V) :
    translate (1 : isometryGroup η) L = L := Submodule.map_id L

theorem translate_mul (g h : isometryGroup η) (L : Submodule k V) :
    translate (g * h) L = translate g (translate h L) :=
  Submodule.map_comp h.val.toLinearMap g.val.toLinearMap L

theorem IsLagrangian.translate (hL : IsLagrangian η L) (g : isometryGroup η) :
    IsLagrangian η (Witt.translate g L) := by
  change L.orthogonalBilin η = L at hL
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := g.val.surjective x
    refine ⟨y, ?_, rfl⟩
    rw [← hL]
    intro z hz
    rw [← g.property z y]
    exact hx _ ⟨z, hz, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    change η (g.val z) (g.val y) = 0
    rw [g.property]
    exact (show IsLagrangian η L from hL).pair_eq_zero hz hy

/-- The graph subspace, with the source coordinate first. -/
abbrev graph (g : isometryGroup η) : Submodule k (V × V) := g.val.toLinearMap.graph

/-- The doubled form of the universal cocycle, in the order `(-η) ⊕ η`. -/
abbrev doubled (η : LinearMap.BilinForm k V) := orthogonalSum (-η) η

theorem doubled_isAlt (h : η.IsAlt) : (doubled η).IsAlt := by
  intro x
  change -η x.1 x.1 + η x.2 x.2 = 0
  rw [h x.1, h x.2, neg_zero, zero_add]

theorem doubled_nondegenerate (h : η.Nondegenerate) : (doubled η).Nondegenerate := by
  constructor
  · intro x hx
    exact Prod.ext (h.1 x.1 fun y => by simpa [doubled] using hx (y, 0))
      (h.1 x.2 fun y => by simpa [doubled] using hx (0, y))
  · intro x hx
    exact Prod.ext (h.2 x.1 fun y => by simpa [doubled] using hx (y, 0))
      (h.2 x.2 fun y => by simpa [doubled] using hx (0, y))

/-- The graph equals its orthogonal complement for the cocycle convention. -/
theorem graph_isLagrangian (h : η.Nondegenerate) (g : isometryGroup η) :
    IsLagrangian (doubled η) (graph g) := by
  apply le_antisymm
  · intro x hx
    change x.2 = g.val x.1
    apply sub_eq_zero.mp
    apply h.2
    intro y
    obtain ⟨z, rfl⟩ := g.val.surjective y
    have hz : -η z x.1 + η (g.val z) x.2 = 0 := hx (z, g.val z) rfl
    rw [map_sub, g.property, sub_eq_neg_add]
    exact hz
  · intro x hx y hy
    change x.2 = g.val x.1 at hx
    change y.2 = g.val y.1 at hy
    change -η y.1 x.1 + η y.2 x.2 = 0
    rw [hy, hx, g.property, neg_add_cancel]

/-- The same graph is Lagrangian for the opposite sign of Lemma A.3.3(1). -/
theorem graph_isLagrangian_opposite (h : η.Nondegenerate) (g : isometryGroup η) :
    IsLagrangian (orthogonalSum η (-η)) (graph g) := by
  have he : (graph g).orthogonalBilin (orthogonalSum η (-η)) =
      (graph g).orthogonalBilin (doubled η) := by
    ext x
    constructor
    · intro hx y hy
      simpa [doubled, neg_add, add_comm] using congrArg Neg.neg (hx y hy)
    · intro hx y hy
      simpa [doubled, neg_add, add_comm] using congrArg Neg.neg (hx y hy)
  exact he.trans (graph_isLagrangian h g)

/-- Embed the symplectic group by action on the second factor. -/
def secondFactor (η : LinearMap.BilinForm k V) : isometryGroup η →* isometryGroup (doubled η) where
  toFun g := ⟨(LinearEquiv.refl k V).prodCongr g.val, by
    intro x y
    change -η x.1 y.1 + η (g.val x.2) (g.val y.2) = -η x.1 y.1 + η x.2 y.2
    rw [g.property]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem secondFactor_injective (η : LinearMap.BilinForm k V) :
    Function.Injective (secondFactor η) := by
  intro g h he
  apply Subtype.ext
  ext x
  exact congrArg (fun t : isometryGroup (doubled η) => (t.val (0, x)).2) he

@[simp] theorem translate_graph (g h : isometryGroup η) :
    translate (secondFactor η g) (graph h) = graph (g * h) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change y.2 = h.val y.1 at hy
    change g.val y.2 = g.val (h.val y.1)
    rw [hy]
  · intro hx
    change x.2 = g.val (h.val x.1) at hx
    exact ⟨(x.1, h.val x.1), rfl, Prod.ext rfl hx.symm⟩

variable [FiniteDimensional k V] [Invertible (2 : k)] (η) (L)

/-- Fan decomposition of an ordered polygon, with value zero for a digon. -/
def maslovPolygon (M : Submodule k V) : List (Submodule k V) → QW k
  | [] => 0
  | N :: rest => maslov η L M N + maslovPolygon N rest

@[simp] theorem maslovPolygon_three (M N : Submodule k V) :
    maslovPolygon η L M [N] = maslov η L M N := add_zero _

theorem maslovPolygon_four (M N P : Submodule k V) :
    maslovPolygon η L M [N, P] = maslov η L M N + maslov η L N P :=
  congrArg (maslov η L M N + ·) (maslovPolygon_three η L N P)

theorem maslov_translate (M N : Submodule k V) (g : isometryGroup η) :
    maslov η (translate g L) (translate g M) (translate g N) = maslov η L M N :=
  maslov_map η L M N η g.val.toLinearMap g.property

/-- The function in Lemma A.3.1, before quotienting the coefficient group. -/
def relativeIndex (g h : isometryGroup η) : QW k :=
  maslov η L (translate g L) (translate (g * h) L)

/-- The function in Lemma A.3.3(2), before quotienting the coefficient group. -/
def graphIndex (g h : isometryGroup η) : QW k :=
  maslov (doubled η) (graph (1 : isometryGroup η)) (graph g) (graph (g * h))

theorem graphIndex_eq_relativeIndex (g h : isometryGroup η) :
    graphIndex η g h = relativeIndex (doubled η) (graph (1 : isometryGroup η))
      (secondFactor η g) (secondFactor η h) := by
  rw [relativeIndex, ← map_mul, translate_graph, translate_graph, mul_one, mul_one]
  rfl

end Langlands.Witt
