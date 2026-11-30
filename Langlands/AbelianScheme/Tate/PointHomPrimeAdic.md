# Prime-adic Tate maps induced by homomorphisms of point groups

The module `Langlands.AbelianScheme.Tate.PointHomPrimeAdic` turns a group
homomorphism `φ : (T ⟶ G.X) →* (T' ⟶ H.X)` between point groups of two commutative group
schemes into maps of their prime-adic Tate modules. The schemes may lie over different
bases and in different universes. `φ` need not come from a morphism of group schemes. Here
`GroupScheme.Tate.Level G T n` is the additive group of `T`-points killed by `n`,
`GroupScheme.Tate.PrimeAdic.Integral G T p` is the `ℤ_[p]`-module of coherent sequences
of `p^n`-torsion points, and `GroupScheme.Tate.PrimeAdic.Rational G T p` is
`ℚ_[p] ⊗[ℤ_[p]] Integral G T p` (module `Langlands.AbelianScheme.Tate.PrimeAdic`).

## Contents

- `pointLevelMap φ n : Level G T n →+ Level H T' n` restricts `φ` to `n`-torsion.
  `pointLevelMap_transition` shows that it commutes with the transition maps `x ↦ x^(m/n)`.
  `pointLevelMap_injective` holds when `φ` is injective. `pointLevelMap_bijective` holds when
  `φ` is injective on `n`-torsion and every `n`-torsion point of the target is the image of
  an `n`-torsion point.
- `PrimeAdic.pointLevelMapLinear` is the same map as a `ℤ_[p]`-linear map on `p^n`-torsion.
  Here `ℤ_[p]` acts through `ℤ/p^n`.
- `PrimeAdic.pointMap p φ : Integral G T p →ₗ[ℤ_[p]] Integral H T' p` applies
  `pointLevelMap` coordinatewise (`evaluation_pointMap`).
- `pointMap_injective`: `pointMap p φ` is injective when `φ` is injective.
  `mem_range_pointMap`: if `φ` is injective, a coherent sequence lies in the range of
  `pointMap p φ` as soon as each of its coordinates is the image of some point. The
  preimages are automatically torsion and coherent, because `φ` is injective.
  `pointMapEquiv`: a bijective `φ` gives a linear equivalence of integral Tate modules.
- `PrimeAdic.rationalPointMap p φ` is the base change of `pointMap p φ` to `ℚ_[p]`, and
  `rationalPointMap_tmul` gives its value on `a ⊗ x`.
- `rationalPointMap_injective`: `ℚ_[p]` is flat over `ℤ_[p]` (a localization), so
  injectivity of `φ` passes to the rational map.
- `rationalPointMap_surjective`: suppose `φ` is injective and there is a fixed `e > 0` such
  that `y^e` lies in the image of `φ` for every target point `y`. Then `e • y` lies in the
  range of `pointMap p φ` for every integral vector `y`. Since `e` is invertible in `ℚ_[p]`,
  the rational map is surjective. `rationalPointMapEquiv` is the resulting linear
  equivalence.
- `pointMap_bijective_of_level`, `rationalPointMap_bijective_of_level` and
  `rationalPointMapEquivOfLevel`: if `pointLevelMap φ (p^n)` is bijective for every `n`,
  then `pointMap p φ` is bijective. The preimages chosen levelwise are coherent by
  injectivity at each level. The rational map is then a linear equivalence (flat base change
  for injectivity, `LinearMap.lTensor_surjective` for surjectivity).

## Provenance

This is internal infrastructure. It formalizes the standard fact that the Tate module
`T_p(G) = lim G[p^n]` is functorial in homomorphisms of torsion groups. It also formalizes
the following fact. Let `φ` be an injective homomorphism of point groups whose cokernel is
killed by a fixed positive integer. Then `φ` induces an isomorphism of rational Tate
modules, namely the base change to `ℚ_p` of the induced map of integral Tate modules.
Injectivity cannot be dropped, already for abstract abelian groups: the zero map
`ℚ_p/ℤ_p → 0` has zero cokernel, but the induced map on rational Tate modules is
`ℚ_p → 0`. The module
`Langlands.AbelianScheme.StrictHenselianInertiaInvariantTateProof` uses these maps in its
proof of SGA 7 I, Exposé IX, Proposition 2.2.5, which is pointwise and rational.
