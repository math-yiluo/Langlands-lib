import Langlands.Endoscopy.Weighted.GradedNilpotentRaising
import Langlands.GroupScheme.Lie.KernelTargetMaps
import Langlands.GroupScheme.Lie.FieldAlgebraLie

/-!
# A graded associated cocharacter of a nilpotent element over a finite field

Waldspurger, *Endoscopie et changement de caractéristique*, Lemme 2.9.1, the first step of the
proof of Lemme 2.9.2 and the integration of the `sl₂`-triple in the proof of Lemme 2.10.2: a
nilpotent element `X` of a grade of a tame grading has a rational cocharacter `χ` of the connected
grade-zero group `G₀` for which `X` has weight `2` and `ad X` maps the weight-`i` part of
`Lie(G₀)` onto the weight-`(i + 2)` part of the grade of `X`, for every `i ≥ 1`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- **Graded associated cocharacter** (Waldspurger, *Endoscopie et changement de
caractéristique*, Lemme 2.9.1, proof of Lemme 2.9.2 and proof of Lemme 2.10.2).

Let `k` be a finite field of characteristic `p`, `G` a connected reductive group over `k` of
absolute rank at most `N` with `WaldspurgerGood N p`, `a` an action of `μ_m` on `G` with `m`
prime to `p`, `j : C ⟶ G` a closed subgroup representing the fixed points of `a` and
`G₀ = identityComponent C`, with `ι = identityComponentι C ≫ j : G₀ ⟶ G`. For every nilpotent
`X` in the grade `r` there is a cocharacter `χ : 𝔾_m ⟶ G₀` over `k` such that `X` has weight `2`
for `χ ≫ ι`, and for every `i ≥ 1` every `y` in the grade `r` of `χ ≫ ι`-weight `i + 2` is
`⁅dι z, X⁆` for some `z ∈ Lie(G₀)` of `χ`-weight `i`. -/
def GradedAssociatedCocharacterStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom], IsConnectedReductive G →
    ∀ N : ℕ, WaldspurgerGood N (ringChar k) →
    splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤ (N : ℕ∞) →
    ∀ (m : ℕ) [NeZero m], (m : k) ≠ 0 →
    ∀ (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G)
      (C : GroupScheme (Spec (CommRingCat.of k))) [Smooth C.X.hom] [IsAffineHom C.X.hom]
      (j : C ⟶ G), a.fixedSubgroup.IsRepresentedBy j → IsClosedSubgroup j →
    ∀ (r : ZMod m) (X : Additive (lieKernel G k)), X ∈ grade a r →
      (∃ ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G,
        X ∈ Geometry.Building.cocharacterPositiveLie ν) →
      ∃ χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ identityComponent C,
        X ∈ weightSpace (χ ≫ identityComponentι C ≫ j)
            (Gm.powerHom (Spec (CommRingCat.of k)) 2) ∧
          ∀ i : ℤ, 1 ≤ i →
            ∀ y ∈ grade a r ⊓ weightSpace (χ ≫ identityComponentι C ≫ j)
                (Gm.powerHom (Spec (CommRingCat.of k)) (i + 2)),
              ∃ z ∈ weightSpace χ (Gm.powerHom (Spec (CommRingCat.of k)) i),
                ⁅Lie.targetMapLinear (identityComponentι C ≫ j) k z, X⁆ = y

end Langlands.Endoscopy.Weighted.GradedNilpotent

end
