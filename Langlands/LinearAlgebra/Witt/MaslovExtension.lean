import Langlands.LinearAlgebra.Witt.MaslovCocycle
import Langlands.GroupTheory.CentralCocycleMapCoordinates

/-! # Changing from graph to relative Maslov coordinates

The extensions and the change of coordinates work for every homomorphism out of
`QW k`. They use the four-term identity through `MaslovIdentities`.
-/

noncomputable section

namespace Langlands.Witt

universe u v

open Langlands.LinearMap.BilinForm (isometryGroup)
open Multiplicative (ofAdd)
open NormalizedTwoCocycle.Extension (inl projection)
attribute [local instance] Langlands.trivialCoefficientAction

variable {k : Type u} [Field k] [Invertible (2 : k)]
  {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {η : LinearMap.BilinForm k V} {L : Submodule k V}
  (hτ : MaslovIdentities.{u}) (ha : η.IsAlt) (hn : η.Nondegenerate)
  (hL : IsLagrangian η L) {A : Type v} [CommGroup A] (χ : Multiplicative (QW k) →* A)

/-- Graph extension with the specified map on Witt coefficients. -/
abbrev GraphExtension := (CentralTwoCocycle.map (graphCocycle hτ ha hn) χ).Extension

/-- Relative extension for the Lagrangian `L` with the same coefficients. -/
abbrev RelativeExtension := (CentralTwoCocycle.map (relativeCocycle hτ ha hn hL) χ).Extension

theorem graph_mul_left (x y : GraphExtension hτ ha hn χ) :
    (x * y).left = x.left * y.left * χ (ofAdd (graphIndex η x.right y.right)) := by
  rw [NormalizedTwoCocycle.Extension.mul_left, CentralTwoCocycle.map_apply, graphCocycle_apply]
  rfl

theorem relative_mul_left (x y : RelativeExtension hτ ha hn hL χ) :
    (x * y).left = x.left * y.left * χ (ofAdd (relativeIndex η L x.right y.right)) := rfl

/-- The quadrilateral cochain gives an extension map over the identity on both ends. -/
def graphToRelativeData :
    NormalizedTwoCocycle.MapData (CentralTwoCocycle.map (graphCocycle hτ ha hn) χ)
      (CentralTwoCocycle.map (relativeCocycle hτ ha hn hL) χ) (MonoidHom.id A)
      (MonoidHom.id (isometryGroup η)) where
  cochain g := χ (ofAdd (graphComparison η L g))
  equivariant _ _ := rfl
  compatible g h := by
    change χ (graphCocycle hτ ha hn (g,h)) * χ (ofAdd (graphComparison η L (g * h))) =
      χ (ofAdd (graphComparison η L g)) * χ (ofAdd (graphComparison η L h)) *
        χ (ofAdd (relativeIndex η L g h))
    rw [graphCocycle_apply, ← map_mul χ, ← map_mul χ, ← map_mul χ]
    exact congrArg χ (congrArg ofAdd (graphComparison_coboundary hτ ha hn hL g h))

/-- The isomorphism adding the image of `b_L` to the first coordinate. -/
def graphToRelative : GraphExtension hτ ha hn χ ≃* RelativeExtension hτ ha hn hL χ :=
  (graphToRelativeData hτ ha hn hL χ).toMulEquiv Function.bijective_id Function.bijective_id

@[simp] theorem graphToRelative_left (x : GraphExtension hτ ha hn χ) :
    (graphToRelative hτ ha hn hL χ x).left =
      x.left * χ (ofAdd (graphComparison η L x.right)) := rfl

@[simp] theorem graphToRelative_right (x : GraphExtension hτ ha hn χ) :
    (graphToRelative hτ ha hn hL χ x).right = x.right := rfl

@[simp] theorem graphToRelative_inl (a : A) :
    graphToRelative hτ ha hn hL χ (inl _ a) = inl _ a :=
  (graphToRelativeData hτ ha hn hL χ).toMonoidHom_inl a

@[simp] theorem projection_graphToRelative (x : GraphExtension hτ ha hn χ) :
    projection _ (graphToRelative hτ ha hn hL χ x) = projection _ x := rfl

/-- Triviality of the base characters implies uniqueness even among homomorphisms. -/
theorem graphToRelative_unique (hchar : ∀ φ : isometryGroup η →* A, φ = 1)
    (f : GraphExtension hτ ha hn χ →* RelativeExtension hτ ha hn hL χ)
    (hi : ∀ a, f (inl _ a) = inl _ a) (hp : ∀ x, (f x).right = x.right) :
    f = (graphToRelative hτ ha hn hL χ).toMonoidHom := by
  let p := MonoidHom.id (isometryGroup η)
  let m := CentralTwoCocycle.mapDataOfHom _ _ p f hi hp
  let d := graphToRelativeData hτ ha hn hL χ
  have hm : m.toMonoidHom = f := CentralTwoCocycle.toMonoidHom_mapDataOfHom _ _ p f hi hp
  apply MonoidHom.ext
  intro x
  rw [← hm]
  apply CentralTwoCocycle.mapDataHom_eq_of_ratio_eq_one _ _ p m d x
  rw [hchar (CentralTwoCocycle.mapDataRatio _ _ p m d)]
  rfl

end Langlands.Witt

end
