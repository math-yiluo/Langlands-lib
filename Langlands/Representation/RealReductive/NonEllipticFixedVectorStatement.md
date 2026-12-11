# Without elliptic regular elements, every `Ad(k)`, `k ∈ K⁰`, fixes a vector of `𝔭`

Module: `Langlands.Representation.RealReductive.NonEllipticFixedVectorStatement`, namespace
`Langlands.RealReductive`.

This file states the theorem and does not prove it.

## Statement

`NonEllipticFixedVectorStatement R`: let `R : RealReductiveGroup 𝔸 G`, with maximal compact
subgroup `K = R.maximalCompact` and Cartan decomposition `𝔤 = 𝔨 ⊕ 𝔭` (`R.realKAlgebra`,
`R.pSpace`). If no element of `G` is elliptic regular (`R.IsEllipticRegular`: regular, with
compact centralizer in `⁰G`), then for every `k` in the identity component of `K`
(`k ∈ connectedComponent (1 : R.maximalCompact)`) there is `X ∈ 𝔭`, `X ≠ 0`, with
`Ad(k) X = X` (`R.maximalCompactAdjoint k X = X`).

The statement covers every group of the class `RealReductiveGroup`. It does not assume that
`G` is connected, that `G` is the group of real points of a connected reductive group
(`R.IsConnectedRealPoints`), or that `⁰G = G`, because the argument below uses none of these. It
restricts `k` to the identity component `K⁰`, because the argument needs `k` to lie in a torus of
`K`. When `G` is connected, so is `K`: the first factor of the inverse of the Cartan
decomposition `K × 𝔭 ≃ G` (`cartanDecomposition`) maps `G` continuously onto `K`. In that case
the statement applies to every `k ∈ K`.

## Consequence

Then `det(1 − Ad(k) | 𝔭) = 0` for all `k ∈ K⁰`. For connected `G`, the Euler–Poincaré density
`tr F(k) · det(1 − Ad(k⁻¹) | 𝔭_ℂ)` is therefore zero on `K`, and with it every Euler–Poincaré
characteristic `ep(𝔤, K; π ⊗ F)` by the Euler–Poincaré principle. This is the case "no compact
Cartan subgroup" of Clozel–Labesse 2011, Lemma 3.1 (p. 111): without Assumption 2.1 there (for
`θ = 1`, rank G = rank K) the Euler–Poincaré measure is zero.

## Proof from the literature

Let `T` be a maximal torus of the compact connected group `K⁰` containing `k`, with Lie algebra
`𝔱`. Its centralizer in `𝔤` is `θ`-stable, hence equal to `𝔱 ⊕ 𝔞` with `𝔞 = 𝔷_𝔭(𝔱)`. Suppose
`𝔞 = 0`. Then `𝔱` is a Cartan subalgebra of `𝔤`, and for generic `Y ∈ 𝔱` the element
`t = exp Y` satisfies `𝔤^{Ad t} = 𝔱`. So the first non-zero coefficient of
`det((s + 1) − Ad t)` sits at `s^{dim 𝔱}`, and `t` is regular. The centralizer `Z_G(t)` is
`θ`-stable, so by the Cartan decomposition every element of it is `k' exp X` with `k' ∈ K` and
`X ∈ 𝔷_𝔭(t) = 0`. Hence `Z_G(t) ⊆ K` is compact, and `t` is elliptic regular, against the
hypothesis. So `𝔞 ≠ 0`, `Ad(T)` fixes `𝔞` pointwise, and `Ad(k)` fixes every vector of `𝔞`.

This is the classical argument about the fundamental Cartan subalgebra `𝔱 ⊕ 𝔞`. It is the
`θ`-stable Cartan subalgebra whose intersection with `𝔨` is maximal abelian in `𝔨` (Wallach,
*Real reductive groups I* (1988), 2.3.4, pp. 57–58, with its construction `𝔱 + 𝔞₁`). It is
compact exactly when `𝔞 = 0`, and otherwise it has a non-zero split part fixed by `T`. The
compactness condition in elliptic regularity is the one of Harish-Chandra 1966, p. 77, as cited
in `Regular.lean`.

## Ingredients in the Library

When this page was written, the Library contained the following ingredients:

- the maximal torus theorem for compact connected linear groups, in
  `Langlands/Geometry/Manifold/LinearLieGroup/CompactMaximalTorus.lean`: `exp` maps the Lie
  algebra onto the group (`Langlands.LinearLieGroup.subset_expUnit_image_of_isCompact`), and every
  element of the Lie algebra is conjugate into a maximal commutative subspace
  (`Langlands.LinearLieGroup.exists_conj_mem_of_isCompact`);
- an invariant positive form for `K`
  (`RealReductiveGroup.isInvariantPositiveForm_compactToUnits_range`,
  `EllipticCartanSubgroupExpProof.lean`);
- the Cartan decomposition `K × 𝔭 ≃ G` for the whole class (`cartanDecomposition`,
  `CartanDecompositionProof.lean`);
- the Weyl discriminant and regularity (`RealReductiveGroup.weylDiscriminant`,
  `RealReductiveGroup.IsRegular`, `Regular.lean`), and the almost-everywhere regularity of
  Cartan subgroups under `R.IsConnectedRealPoints` (`RealReductiveGroup.ae_isRegular_cartanSubgroup`,
  `CartanWeylSubgroup.lean`).

At that time the Library had no declaration for two steps. The first is, for the whole class,
that the index of the Weyl discriminant equals `dim 𝔱` for a compact Cartan subalgebra `𝔱` and
that the discriminant is non-zero at `exp Y` for generic `Y ∈ 𝔱`. The second is the
decomposition `𝔷_𝔤(𝔱) = 𝔱 ⊕ 𝔷_𝔭(𝔱)` together with the compactness of the centralizer of such an
element.
