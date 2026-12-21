import Langlands.Endoscopy.Weighted.GradedNilpotentRaising
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Mathlib.Algebra.Lie.Sl2

/-!
# Graded Jacobson–Morozov over a finite field

This is the bracket part of Waldspurger, *Endoscopie et changement de caractéristique*,
Lemme 2.9.1, for a tame grading. A nonzero nilpotent element `X` of grade `r` in `Lie(G)`
is the nilpositive element of an `sl₂`-triple `IsSl2Triple H X Y` with `H` in grade `0`
and `Y` in grade `-r`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- **Graded Jacobson–Morozov** (Waldspurger, *Endoscopie et changement de caractéristique*,
Lemme 2.9.1).

Let `k` be a finite field of characteristic `p`, `G` a connected reductive group over `k` of
absolute rank at most `N` with `WaldspurgerGood N p`, and `a` an action of `μ_m` on `G` with `m`
prime to `p`. For every nonzero `X` in the grade `r` that some `k`-cocharacter of `G` contracts,
there are `H` in the grade `0` and `Y` in the grade `-r` such that `(H, X, Y)` is an
`sl₂`-triple with `⁅X, Y⁆ = H ≠ 0`, `⁅H, X⁆ = 2 • X` and `⁅H, Y⁆ = -(2 • Y)`. -/
def GradedJacobsonMorozovStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom], IsConnectedReductive G →
    ∀ N : ℕ, WaldspurgerGood N (ringChar k) →
    splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤ (N : ℕ∞) →
    ∀ (m : ℕ) [NeZero m], (m : k) ≠ 0 →
    ∀ (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G)
      (r : ZMod m) (X : Additive (lieKernel G k)), X ∈ grade a r → X ≠ 0 →
      (∃ ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G,
        X ∈ Geometry.Building.cocharacterPositiveLie ν) →
      ∃ H ∈ grade a 0, ∃ Y ∈ grade a (-r), IsSl2Triple H X Y

end Langlands.Endoscopy.Weighted.GradedNilpotent

end
