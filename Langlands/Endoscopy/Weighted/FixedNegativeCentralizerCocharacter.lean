import Langlands.Endoscopy.Weighted.GradedAssociatedCocharacter

/-!
# A rational cocharacter of the connected fixed group with no negative centralizer

Let `k` be a finite field, `G` a connected reductive group over `k`, `a` a tame action of
`μ_m` on `G` with fixed-point group `C` and `G₀ = C°`, and `X` a nilpotent element of a grade of
`a`. This file states that there is a cocharacter `χ` of `G₀` over `k` such that `X` has weight
`2` for `χ` and `ad X` is injective on every negative weight space of `χ` in `Lie(G)`.

This is the condition `𝔤_X ⊆ ⨁_{i ≥ 0} 𝔤(i; χ)` of Jantzen, *Nilpotent orbits in
representation theory*, Proposition 5.8 and of Premet, *Nilpotent orbits in good characteristic
and the Kempf–Rousseau theory*, Theorem A(i), for a cocharacter chosen rationally inside the
connected fixed group. The file states the proposition and does not prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- **A rational cocharacter of `G₀` with no negative centralizer.**

The hypotheses are those of `GradedAssociatedCocharacterStatement`: `k` is a finite field of
characteristic `p`, `G` is a connected reductive group over `k` of absolute rank at most `N` with
`WaldspurgerGood N p`, `a` is an action of `μ_m` on `G` with `m` prime to `p`, `j : C ⟶ G` is a
closed subgroup representing the fixed points of `a`, and `G₀ = identityComponent C` with
`ι = identityComponentι C ≫ j`. For every nilpotent `X` in the grade `r` there is a cocharacter
`χ : 𝔾_m ⟶ G₀` over `k` such that `X` has weight `2` for `χ ≫ ι`, and for every `i < 0` the
only vector `c` of `χ ≫ ι`-weight `i` in `Lie(G)` with `⁅c, X⁆ = 0` is `c = 0`.

For `X = 0` the trivial cocharacter works. -/
def FixedNegativeCentralizerCocharacterStatement : Prop :=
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
          ∀ i : ℤ, i < 0 →
            ∀ c ∈ weightSpace (χ ≫ identityComponentι C ≫ j)
                (Gm.powerHom (Spec (CommRingCat.of k)) i),
              ⁅c, X⁆ = 0 → c = 0

end Langlands.Endoscopy.Weighted.GradedNilpotent
