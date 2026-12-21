import Langlands.Endoscopy.Weighted.GradedSl2Integration

/-!
# Normalized cocharacters of `sl₂`-triples over an algebraically closed field

Over an algebraically closed field `K` of good characteristic `p`, an `sl₂`-triple `(H, X, Y)`
of `Lie(G)` with nilpotent `X` comes from a cocharacter `χ` of `G`: the differential of `χ` is
`H`, `X` has `χ`-weight `2`, every `χ`-weight `w` of `Lie(G)` satisfies `|w| < p`, and `χ` is
killed by every character of `G`. This is the integration of `sl₂`-triples to cocharacters in
the theory of associated cocharacters (Premet, *Nilpotent orbits in good characteristic and the
Kempf–Rousseau theory*, J. Algebra 260 (2003); Jantzen, *Nilpotent orbits in representation
theory*, §5; Stewart–Thomas, *The Jacobson–Morozov theorem and complete reducibility of Lie
subalgebras*, Proc. LMS 116 (2018)). The module states the existence of such a cocharacter and
its uniqueness under these four conditions.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

/-- A **normalized cocharacter** of the pair `(H, X)`: a cocharacter `χ : 𝔾_m ⟶ G` over the
field `K` with `dχ(1) = H`, with `X` in the `χ`-weight space of weight `2`, with vanishing
`χ`-weight spaces of `Lie(G)` in every weight `w` with `ringChar K ≤ |w|`, and with `χ ≫ c`
trivial for every character `c : G ⟶ 𝔾_m`. -/
def IsNormalizedSl2Cocharacter {K : Type u} [Field K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (H X : Additive (lieKernel G K))
    (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G) : Prop :=
  Lie.cocharacterLieVector χ = H ∧
    X ∈ weightSpace χ (Gm.powerHom (Spec (CommRingCat.of K)) 2) ∧
    (∀ w : ℤ, (ringChar K : ℤ) ≤ |w| →
      weightSpace χ (Gm.powerHom (Spec (CommRingCat.of K)) w) = ⊥) ∧
    ∀ c : G ⟶ (Gm (Spec (CommRingCat.of K))).toGrp,
      χ ≫ c = CommGroupScheme.groupHom (Gm.powerHom (Spec (CommRingCat.of K)) 0)

/-- **Existence of a normalized cocharacter of an `sl₂`-triple** over an algebraically closed
field (Premet 2003; Jantzen, *Nilpotent orbits in representation theory*, §5; Stewart–Thomas
2018, for `p` larger than the Coxeter number).

Let `K` be an algebraically closed field of characteristic `p`, `G` a connected reductive group
over `K` of rank at most `N` with `WaldspurgerGood N p`, and `(H, X, Y)` an `sl₂`-triple of
`Lie(G)` whose nilpositive element `X` is contracted by some cocharacter of `G`. Then `(H, X)`
has a normalized cocharacter. -/
def GeometricSl2CocharacterExistenceStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom], IsConnectedReductive G →
    ∀ N : ℕ, WaldspurgerGood N (ringChar K) → splitRank G ≤ (N : ℕ∞) →
    ∀ H X Y : Additive (lieKernel G K),
      (∃ ν : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G,
        X ∈ Geometry.Building.cocharacterPositiveLie ν) →
      IsSl2Triple H X Y →
      ∃ χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G, IsNormalizedSl2Cocharacter H X χ

/-- **Uniqueness of the normalized cocharacter of an `sl₂`-triple** over an algebraically closed
field.

Under the hypotheses of `GeometricSl2CocharacterExistenceStatement`, any two normalized
cocharacters of `(H, X)` are equal. -/
def GeometricSl2CocharacterUniquenessStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom], IsConnectedReductive G →
    ∀ N : ℕ, WaldspurgerGood N (ringChar K) → splitRank G ≤ (N : ℕ∞) →
    ∀ H X Y : Additive (lieKernel G K),
      (∃ ν : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G,
        X ∈ Geometry.Building.cocharacterPositiveLie ν) →
      IsSl2Triple H X Y →
      ∀ χ χ' : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G,
        IsNormalizedSl2Cocharacter H X χ → IsNormalizedSl2Cocharacter H X χ' → χ = χ'

end Langlands.Endoscopy.Weighted.GradedNilpotent

end
