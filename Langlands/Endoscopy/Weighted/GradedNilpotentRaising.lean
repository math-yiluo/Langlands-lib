import Langlands.Endoscopy.Weighted.RationalLie
import Langlands.Endoscopy.Weighted.GoodPrime
import Langlands.GroupScheme.Lie.ActionWeights
import Langlands.GroupScheme.Torus.FiniteOrderDiagonalizableAction
import Langlands.GroupScheme.Torus.DiagonalizableCharacterProof
import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.Geometry.Building.KPNilpotentCoset

/-!
# Raising a graded nilpotent orbit over a finite field by an adapted cocharacter

Waldspurger, *Endoscopie et changement de caractéristique*, Lemmes 2.9.1, 2.9.2 and 2.10.2,
in the form of the finite-field input: for a connected reductive group over a finite field with
a tame grading of its Lie algebra, every nilpotent element `X` of a grade admits, after rational
conjugation by the connected grade-zero group, a rational cocharacter of a prescribed maximal
split torus of that group for which `X` has weight `2` and `X + Z` is conjugate to `X` for every
`Z` of the same grade with weights `≥ 3`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

variable {k : Type u} [Field k]

/-- The grade `r ∈ ℤ/m` of a tame grading, given as an action `a` of the group `μ_m` of `m`-th
roots of unity on `G`: the weight space in `Lie(G)` of the character `ζ ↦ ζ ^ r` of `μ_m`. -/
def grade {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] {m : ℕ} [NeZero m]
    (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G) (r : ZMod m) :
    Submodule k (Additive (lieKernel G k)) :=
  a.lieWeightSpace (𝟙 _)
    (DiagonalizableCharacter.evalCharacter (CommRingCat.of k) (ULift.{u} (ZMod m)) (ULift.up r))

/-- For a cocharacter `ν : 𝔾_m → G`, the sum `𝔤(≥ n; ν)` of the weight spaces of `Ad ∘ ν` in
`Lie(G)` of the characters `t ↦ t ^ i` with `i ≥ n`. -/
def weightAtLeast {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (n : ℤ) :
    Submodule k (Additive (lieKernel G k)) :=
  ⨆ (i : ℤ) (_ : n ≤ i), weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) i)

/-- **Raising a graded nilpotent orbit by an adapted cocharacter** (Waldspurger, *Endoscopie et
changement de caractéristique*, Lemmes 2.9.1, 2.9.2 and 2.10.2, over the residue field).

Let `k` be a finite field of characteristic `p`, `G` a connected reductive group over `k` of
absolute rank at most `N` with `p` good for `N` in the sense of `WaldspurgerGood`, and `a` an
action on `G` of the group `μ_m` of `m`-th roots of unity, `m` prime to `p`. Let `j : C ⟶ G` be a
closed subgroup representing the fixed points of `a`, `G₀` its identity component and
`s : S ⟶ G₀` a maximal split torus. For every `X` in the grade `r` that is nilpotent there are
`g ∈ G₀(k)` and a cocharacter `μ` of `S` such that, for `ν = μ ≫ s ≫ (G₀ ⟶ G)` and `Y = Ad(g) X`,
`Y` has weight `2` for `ν` and every `Z` in the grade `r` with `ν`-weights `≥ 3` satisfies
`Ad(h) Y = Y + Z` for some `h ∈ G₀(k)`. -/
def GradedNilpotentRaisingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom], IsConnectedReductive G →
    ∀ N : ℕ, WaldspurgerGood N (ringChar k) →
    splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤ (N : ℕ∞) →
    ∀ (m : ℕ) [NeZero m], (m : k) ≠ 0 →
    ∀ (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G)
      (C : GroupScheme (Spec (CommRingCat.of k))) [Smooth C.X.hom] [IsAffineHom C.X.hom]
      (j : C ⟶ G), a.fixedSubgroup.IsRepresentedBy j → IsClosedSubgroup j →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of k))) (s : S.toGrp ⟶ identityComponent C),
      IsMaximalSplitTorus s →
    ∀ (r : ZMod m) (X : Additive (lieKernel G k)), X ∈ grade a r →
      (∃ ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G,
        X ∈ Geometry.Building.cocharacterPositiveLie ν) →
      ∃ (g : rationalPoints (identityComponent C))
        (μ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ S.toGrp),
        rationalPoints.map (identityComponentι C ≫ j) g • X ∈
            weightSpace (μ ≫ s ≫ identityComponentι C ≫ j)
              (Gm.powerHom (Spec (CommRingCat.of k)) 2) ∧
          ∀ Z ∈ grade a r ⊓ weightAtLeast (μ ≫ s ≫ identityComponentι C ≫ j) 3,
            ∃ h : rationalPoints (identityComponent C),
              rationalPoints.map (identityComponentι C ≫ j) h •
                  (rationalPoints.map (identityComponentι C ≫ j) g • X) =
                rationalPoints.map (identityComponentι C ≫ j) g • X + Z

end Langlands.Endoscopy.Weighted.GradedNilpotent

end
