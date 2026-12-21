import Langlands.Endoscopy.Weighted.GradedNilpotentRaising
import Langlands.GroupScheme.Lie.KernelTargetMaps
import Langlands.GroupScheme.Lie.FieldAlgebraLie
import Langlands.GroupScheme.Lie.CocharacterGrading
import Mathlib.Algebra.Lie.Sl2

/-!
# Integrating a graded `sl₂`-triple to a cocharacter of the grade-zero group

The proof of Waldspurger's Lemme 2.10.2 in *Endoscopie et changement de caractéristique*
uses the diagonal cocharacter of a lift of a graded `sl₂`-triple. This formulation asks for
a rational cocharacter of the connected fixed group with the prescribed differential,
weight two on `X` and an explicit bound on all adjoint weights.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- **Cocharacter of a graded `sl₂`-triple**, motivated by the proof of Waldspurger,
*Endoscopie et changement de caractéristique*, Lemme 2.10.2.

Let `k` be a finite field of characteristic `p`, `G` a connected reductive group over `k` of
absolute rank at most `N` with `WaldspurgerGood N p`, `a` an action of `μ_m` on `G` with `m`
prime to `p`, `j : C ⟶ G` a closed subgroup representing the fixed points of `a` and
`G₀ = identityComponent C`, with `ι = identityComponentι C ≫ j : G₀ ⟶ G`. Let `(H, X, Y)` be an
`sl₂`-triple with `X` in the grade `r` contracted by some `k`-cocharacter of `G`, `H` in the
grade `0` and `Y` in the grade `-r`. Then there is a cocharacter `χ : 𝔾_m ⟶ G₀` over `k` such that
`d(χ ≫ ι)(1) = H`, `X` has `(χ ≫ ι)`-weight `2`, and the `(χ ≫ ι)`-weight spaces of `Lie(G)`
vanish in every weight `w` with `p ≤ |w|`. -/
def GradedSl2IntegrationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom], IsConnectedReductive G →
    ∀ N : ℕ, WaldspurgerGood N (ringChar k) →
    splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤ (N : ℕ∞) →
    ∀ (m : ℕ) [NeZero m], (m : k) ≠ 0 →
    ∀ (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G)
      (C : GroupScheme (Spec (CommRingCat.of k))) [Smooth C.X.hom] [IsAffineHom C.X.hom]
      (j : C ⟶ G), a.fixedSubgroup.IsRepresentedBy j → IsClosedSubgroup j →
    ∀ (r : ZMod m) (H X Y : Additive (lieKernel G k)),
      X ∈ grade a r → H ∈ grade a 0 → Y ∈ grade a (-r) →
      (∃ ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G,
        X ∈ Geometry.Building.cocharacterPositiveLie ν) →
      IsSl2Triple H X Y →
      ∃ χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ identityComponent C,
        Lie.cocharacterLieVector (χ ≫ identityComponentι C ≫ j) = H ∧
        X ∈ weightSpace (χ ≫ identityComponentι C ≫ j)
            (Gm.powerHom (Spec (CommRingCat.of k)) 2) ∧
        ∀ w : ℤ, (ringChar k : ℤ) ≤ |w| →
          weightSpace (χ ≫ identityComponentι C ≫ j)
            (Gm.powerHom (Spec (CommRingCat.of k)) w) = ⊥

end Langlands.Endoscopy.Weighted.GradedNilpotent

end
