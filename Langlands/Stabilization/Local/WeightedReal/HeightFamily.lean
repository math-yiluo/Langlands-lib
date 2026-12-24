import Langlands.Stabilization.Local.WeightedReal.OrbitalIntegral

/-! # The exponential family of the real heights

For the real Levi data `X : RealJData D R a` and `g ∈ G(ℝ)`, the heights
`H_P(g)`, `P ∈ 𝓟(M)`, of the initial coordinates give the exponential family
`v_P(λ, g) = e^{-λ(H_P(g))}` (Arthur 2005, §18, p.102). The statement
`HeightFamilyStatement` asserts that it is a `(G, M)`-family and that, for every
Levi space `𝔞_L ⊆ 𝔞_M` of a Levi subgroup `L ⊇ M`, the value at zero of the
`(G, L)`-family `v_Q(λ, g) = v_P(λ, g)` (`P ⊆ Q`, `λ ∈ i𝔞_L^*`) is the weight
`X.weight L g`, provided the heights of the larger Levi subgroups are the
projections of the initial ones (`IsHeightCompatible`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Classical
open Langlands.GroupScheme Langlands.GMFamily Langlands.Endoscopy.Weighted

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

namespace RealJData

variable {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
  {D : LeviChart θ τ}

/-- The height `H_P(g) ∈ 𝔞_M^G ⊆ 𝔞_M` of the initial coordinates at the chamber
`S = P ∈ 𝓟(M)`, and `0` at a set of roots that is not a chamber of `a`. -/
def chamberHeight [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) (g : rationalPoints G)
    (S : Finset E) : a :=
  if h : S ∈ parabolics R a then Submodule.inclusion inf_le_left (X.A.height ⟨S, h⟩ g) else 0

/-- The exponential family `v_P(iΛ, g) = e^{-iΛ(H_P(g))}`, `P ∈ 𝓟(M)`, of the
heights of `g` (Arthur 2005, (18.1)). -/
def heightFamilyAt [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine M.X.left]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) (g : rationalPoints G) :
    Finset E → StrongDual ℝ a → ℂ :=
  heightFamily a (X.chamberHeight g)

/-- **Compatibility of the heights of the larger Levi subgroups.** For every Levi
space `𝔞_L ⊆ 𝔞_M` other than `𝔞_M`, every chamber `Q ∈ 𝓟(L)` and every chamber
`P ∈ 𝓟(M)` with `P ⊆ Q` (the positive roots of `Q` are among those of `P`), the
height `H_Q(g)` of the coordinates of `L` is the orthogonal projection onto `𝔞_L`
of the height `H_P(g)` of the initial coordinates, for every `g ∈ G(ℝ)`. -/
def IsHeightCompatible [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) : Prop :=
  ∀ L : leviSpaces R a, L.val ≠ a → ∀ (Q : parabolics R L.val) (S : parabolics R a),
    Q.val ⊆ S.val → ∀ g : rationalPoints G,
      (((X.larger L).A.height Q g : relativeSpace R L.val) : E) =
        L.val.starProjection (X.A.height S g : E)

end RealJData

/-- **The weights as values at zero of the induced height families** (Arthur
2005, §17, p.99, and §18, p.102).

Assume the heights of the larger Levi subgroups are compatible with the initial
ones (`IsHeightCompatible`). Then for every `g ∈ G(ℝ)`:

1. the exponential family `v_P(λ, g) = e^{-λ(H_P(g))}` is a `(G, M)`-family;
2. for every Levi space `𝔞_L ⊆ 𝔞_M` in `leviSpaces R a`, the value at zero
   `familyZeroValue` of the `(G, L)`-family induced by it,
   `v_Q(λ, g) = v_P(λ, g)` for `P ⊆ Q` and `λ ∈ i𝔞_L^*`, is the weight
   `X.weight L g`: the volume of the convex hull of the points `-H_Q(g)`,
   `Q ∈ 𝓟(L)`, in `𝔞_L^G`. -/
def HeightFamilyStatement {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G}
    {τ : M ≅ M} {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {R : Finset E}
    {a : Submodule ℝ E} (X : RealJData D R a) : Prop :=
  X.IsHeightCompatible → ∀ g : rationalPoints G,
    IsFamily R a (X.heightFamilyAt g) ∧
      ∀ L : leviSpaces R a,
        familyZeroValue R L.val (inducedFamily R L.val a (X.heightFamilyAt g)) =
          (X.weight L g : ℂ)

#check @HeightFamilyStatement

end Langlands.Stabilization.Local.WeightedReal
