# Homomorphisms from split tori to abelian varieties are zero

The module `Langlands.AbelianScheme.SplitTorusAbelianHomZero` proves that over an infinite
field `k` every homomorphism from a split torus `𝔾_m^I` to an abelian variety is zero. It
states this as the proposition `Langlands.AbelianScheme.SplitTorusAbelianHomZeroStatement` and
proves it as the theorem `Langlands.AbelianScheme.splitTorusAbelianHomZero`.

## Statement

`SplitTorusAbelianHomZeroStatement` quantifies over a field `k` (universe `u`) with
`[Infinite k]`, a finite index type `I` (universe `u`), an abelian scheme
`B : AbelianScheme (Spec (CommRingCat.of k))` and a homomorphism of commutative group schemes
`f : GroupScheme.splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I ⟶ B.toCommGroupScheme`.
It asserts `f = 0`, the zero of the additive group of homomorphisms of commutative group
schemes (the homomorphism that sends every point to the unit).

## Source

The result is the group-theoretic form of the classical fact that every rational map from
`ℙ¹` to an abelian variety is constant (J. S. Milne, *Abelian Varieties*, in *Arithmetic
Geometry*, Springer, 1986, Corollary 3.8). Milne deduces that corollary from the rigidity
theorem for rational maps from group varieties. The proof in this module is different. It uses
only that the structure morphism of `B` is proper, through the valuative criterion over the
power series ring `k⟦X⟧`. Smoothness and geometric connectedness of `B` are not used. The
hypothesis that `k` is infinite enters only through the density of rational points of `𝔾_m`.

## Contents

All declarations except the statement and the main theorem live in the namespace
`Langlands.AbelianScheme.SplitTorusAbelianHomZero`.

- `gm_affinePointsEquiv_homMk`: the identification `Gm.affinePointsEquiv` of points of `𝔾_m`
  over an affine test scheme `Spec A` with units of `A` is natural along the morphism
  `Spec A' ⟶ Spec A` induced by a ring homomorphism `A ⟶ A'`, packaged as a morphism over `S`.
  It is `Gm.affinePointsEquiv_naturality`.
- `point_ext_of_fractionRing`: two points of an abelian scheme with values in `Spec R`, for a
  valuation ring `R` with fraction field `K`, are equal when their restrictions to `Spec K` are
  equal. This is the uniqueness half of the valuative criterion (`IsSeparated.valuativeCriterion`
  applied to the structure morphism of the abelian scheme).
- `gm_comp_eq_one`: for an abelian scheme `B` over `Spec k` (any field `k`), a homomorphism
  `g : 𝔾_m ⟶ B` of group schemes and a rational point `c` of `𝔾_m`, the image `c ≫ g` is the
  unit point. Let `c₀ ∈ kˣ` be the unit corresponding to `c`, `R = k⟦X⟧`, `K` its fraction
  field, and `σ` the automorphism `rescale c₀` of `R` (`X ↦ c₀ X`), extended to `K`.
  1. The point `x_K` of `𝔾_m` over `K` given by the unit `X` satisfies `σ^* x_K = c · x_K`,
     because `σ(X) = c₀ X`.
  2. By the existence half of the valuative criterion (`B` is universally closed), the point
     `g(x_K)` of `B` extends to a point `P` over `R`.
  3. The points `σ^* P` and `g(c) · P` over `R` both restrict over `K` to `g(σ^* x_K) =
     g(c) · g(x_K)`, so they are equal by `point_ext_of_fractionRing`.
  4. Pull this equality back along the residue map `R ⟶ k` (`constantCoeff`), which satisfies
     `constantCoeff ∘ σ = constantCoeff`. With `P₀` the pullback of `P` this gives
     `P₀ = g(c) · P₀` in the group of rational points of `B`, hence `g(c) = 1`.
- `gm_hom_eq_zero`: for an infinite field `k`, every homomorphism of commutative group schemes
  `𝔾_m ⟶ B` is zero. `𝔾_m` is a split torus (`isSplitTorus_gm`), hence integral
  (`IsSplitTorus.isIntegral`), and its rational points are dense
  (`TorusDensity.dense_rationalPoints_of_isSplitTorus_baseChange` with the trivial extension
  `K = k`). Morphisms from a reduced scheme to a separated scheme that agree on a dense set of
  rational points are equal (`hom_ext_of_denseRationalPoints`), and `gm_comp_eq_one` shows
  that the homomorphism agrees with the unit homomorphism on rational points.
- `splitTorusAbelianHomZero`: proves the statement. The identity of the split torus is the sum
  over `i ∈ I` of the coordinate character `proj i` followed by the coordinate cocharacter
  `single i` (`splitTorus.sum_proj_comp_single`). Hence `f` is the sum of the composites
  `proj i ≫ (single i ≫ f)`, and each `single i ≫ f : 𝔾_m ⟶ B` is zero by `gm_hom_eq_zero`.
