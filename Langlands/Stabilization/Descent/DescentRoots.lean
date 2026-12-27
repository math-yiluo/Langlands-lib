import Langlands.Global.Factors.HeckeMultiplicativeProductFormula
import Mathlib.Topology.Algebra.Group.Units

/-! # Root orbit factors of the quotient in MW VII.6.9 (4) -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global HeckeFunctionalEquation Filter Topology
open scoped Classical

universe u

/-- After finite changes outside the distinguished places, the local values
converge to those at a principal idele, with a common finite control set. -/
def PrincipalLimits {X : Type u} (l : Filter X) {K : Type} [Field K] [NumberField K]
    (χ : HeckeCharacter K) (f : X → Ideles K) (c : K) : Prop :=
  ∃ (b : Kˣ) (S : Finset (FinitePlace K)), b.val = c ∧ multiplicativeIntegralControl χ ⊆ S ∧
    nonunitPlaces (diagonalUnits K b) ⊆ S ∧ (∀ᶠ x in l, nonunitPlaces (f x) ⊆ S) ∧
    (∀ w : InfinitePlace K,
      Tendsto (fun x => χ.infiniteComponent w (infiniteIdeleProjection K w (f x))) l
        (𝓝 (χ.infiniteComponent w (infiniteIdeleProjection K w (diagonalUnits K b))))) ∧
    ∀ w ∈ S, Tendsto (fun x => χ.finiteComponent w (finiteIdeleProjection K w (f x))) l
      (𝓝 (χ.finiteComponent w (finiteIdeleProjection K w (diagonalUnits K b))))

/-- An orbit of indivisible restricted roots in the product of the second
transfer factors. `z` is the norm at ν, `s` and `s'` the two dual norms. -/
structure ComparisonRoot {X : Type u} (l : Filter X) where
  K : Type
  [field : Field K]
  [numberField : NumberField K]
  χ : HeckeCharacter K
  two : Prop
  z : Kˣ
  a : Kˣ
  s : ℂˣ
  s' : ℂˣ
  argument : X → Ideles K
  minus : X → Ideles K
  plus : X → Ideles K
  minus_eq : ∀ᶠ x in l, (minus x).val * (diagonalUnits K a).val = (argument x).val - 1
  plus_eq : two → ∀ᶠ x in l, (plus x).val = (argument x).val + 1
  minus_limit : z.val ≠ 1 → PrincipalLimits l χ minus ((z.val - 1) / a.val)
  plus_limit : two → z.val ≠ -1 → PrincipalLimits l χ plus (z.val + 1)
  one_match : ¬two → z.val = 1 → s' = s
  square_match : two → z.val = 1 → s' ^ 2 = s ^ 2
  negative_match : two → z.val = -1 → s' = s

attribute [instance] ComparisonRoot.field ComparisonRoot.numberField

namespace ComparisonRoot

variable {X : Type u} {l : Filter X} (R : ComparisonRoot l)

/-- The tests for the minus and plus factors use different dual roots in type two. -/
def factor (b : ℂˣ) (x : X) : ℂˣ :=
  (if (if R.two then b ^ 2 else b) = 1 then 1 else R.χ.onIdeles (R.minus x)) *
  (if R.two ∧ b ≠ 1 then R.χ.onIdeles (R.plus x) else 1)

end ComparisonRoot

/-- The regular principal-idele argument, the type two product identity,
and cancellation for the quotient across all orbits in (4). -/
def DescentRootsStatement : Prop :=
  ∀ {X : Type u} (l : Filter X),
    (∀ {K : Type} [Field K] [NumberField K] (χ : HeckeCharacter K) (f : X → Ideles K) (c : K),
      PrincipalLimits l χ f c → Tendsto (fun x => χ.onIdeles (f x)) l (𝓝 1)) ∧
    ∀ {J : Type u} [Fintype J] (r : J → ComparisonRoot l),
      (∀ i, let R := r i
            (R.two → ∀ᶠ x in l, (R.minus x * R.plus x).val * (diagonalUnits R.K R.a).val =
              (R.argument x).val ^ 2 - 1) ∧
            Tendsto (fun x => R.factor R.s' x / R.factor R.s x) l (𝓝 1)) ∧
      Tendsto (fun x => (∏ i, (r i).factor (r i).s' x) / ∏ i, (r i).factor (r i).s x) l (𝓝 1)

end Langlands.Stabilization.Descent
