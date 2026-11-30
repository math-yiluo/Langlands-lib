# Prime-adic Tate maps of monomorphisms and of split tori

The module `Langlands.AbelianScheme.Tate.SplitTorusPrimeAdic` proves elementary facts about
the rational prime-adic Tate maps `GroupScheme.Tate.PrimeAdic.rationalMap T p f` of
homomorphisms `f : G ⟶ H` of commutative group objects over a scheme `S`, at a test object
`T : Over S`, for a prime `p`. All declarations are in
`Langlands.GroupScheme.Tate.PrimeAdic`.

## Contents

- `rationalMap_one`: the trivial homomorphism `1 : G ⟶ H` induces the zero map. This follows
  from `rationalMap_mul`, since `rationalMap (1 * 1) = rationalMap 1 + rationalMap 1`.
- `map_eq_pointMap` and `rationalMap_eq_rationalPointMap`: the integral and rational Tate
  maps of `f` are the Tate maps `pointMap` and `rationalPointMap` of the homomorphism of
  point groups `GroupScheme.postcompPoints T f`, `x ↦ x ≫ f`. Both sides act on each
  torsion level by composition with `f`.
- `rationalMap_injective_of_mono`: if the underlying morphism of schemes `f.hom.hom.left` is
  a monomorphism, then `rationalMap T p f` is injective. Postcomposition with `f` is then
  injective on `T`-points, and `rationalPointMap_injective` applies (`ℚ_p` is flat over
  `ℤ_p`).
- `nontrivial_rational_gm`: for a separably closed field `k` with `(p : k) ≠ 0`, the
  rational `p`-adic Tate module of the multiplicative group `Gm (Spec k)` at its `k`-points
  is nonzero. The comparison `Gm.TateComparison.affinePrimeRationalEquiv` identifies it with
  `TateTwist.Rational k p`. The integral twist is free of rank one over `ℤ_p`
  (`TateTwist.integralRankOne`), so `TateTwist.Rational k p ≅ ℚ_p ⊗ ℤ_p ≅ ℚ_p`.
- `rationalSingle T p I i` and `rationalProj T p I i`: the rational Tate maps of the
  coordinate cocharacter `splitTorus.single S I i : Gm S ⟶ 𝔾_m^I` and of the coordinate
  character `splitTorus.proj S I i : 𝔾_m^I ⟶ Gm S` of the split torus over `S`, for a finite
  index type `I`.
- `rationalProj_rationalSingle`: `rationalProj j (rationalSingle i v)` is `v` if `i = j` and
  `0` otherwise. This is `splitTorus.single_comp_proj` (`single i ≫ proj j` is `𝟙` or `0`)
  together with `rationalMap_comp`, `rationalMap_id` and `rationalMap_one`.
- `linearIndependent_rationalSingle`: for `v ≠ 0`, the family `i ↦ rationalSingle i v` is
  linearly independent over `ℚ_p`. Applying `rationalProj i` to a vanishing linear
  combination `∑ c_j • rationalSingle j v` leaves `c_i • v = 0`, so `c_i = 0`.
- `exists_linearIndependent_rational_splitTorus`: for a separably closed field `k` with
  `(p : k) ≠ 0` and a finite type `I`, the rational `p`-adic Tate module of
  `splitTorus (Spec k) I` at its `k`-points contains a linearly independent family indexed
  by `I`: the images of a nonzero vector of `V_p(𝔾_m)` (`nontrivial_rational_gm`) under the
  coordinate cocharacters. Hence its dimension is at least the cardinality of `I`.

## Provenance

These are internal consequences of the Library's prime-adic Tate modules
(`Langlands.AbelianScheme.Tate.PrimeAdic`, `Langlands.AbelianScheme.Tate.PointHomPrimeAdic`),
the comparison of the Tate module of `𝔾_m` with the roots-of-unity twist
(`Langlands.AbelianScheme.Tate.MultiplicativePrimeAffine`), the rank-one theorem
`TateTwist.integralRankOne`, and the coordinate characters and cocharacters of split tori
(`Langlands.GroupScheme.Torus.Lattice`). The underlying mathematics is the standard fact that
`V_p(𝔾_m^I) ≅ V_p(𝔾_m)^I` has dimension `|I|` over a separably closed field of
characteristic different from `p`; the module proves only the lower bound.
