# Positive-depth norm coverage for weakly induced tori: proof

This file proves `WeaklyInducedTorusPositiveNormCoverageStatement` as
the theorem `weaklyInducedTorusPositiveNormCoverage`, at an arbitrary
universe `u`. This is Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Proposition B.6.6 (printed pp. 671–672).

Let `K = UnramifiedClosure F`, the maximal unramified extension of the
non-archimedean local field `F` inside the separable closure
`Ω = SeparableClosure F`. Let `T` be a `K`-torus with
`IsWeaklyInducedTorus F T`. Fix a finite, tamely ramified
intermediate field `K ⊆ L ⊆ Ω` such that the base change `T_L` is
induced. For every depth `r > 0`, the theorem uses these witnesses:

- `S = AffineWeil.commGroupScheme K L (baseChanged K L T.toGrp)`, the
  actual Weil restriction `Res_{L/K}(T_L)`;
- `n = Additive.ofMul (GaloisNorm.norm K L T)`, the Galois norm
  `Res_{L/K}(T_L) → T`.

The image of `localTorusFiltration F S _ r` under the norm is
`localTorusFiltration F T hT r`.

## Statements

- `map_galoisNorm_localTorusFiltration_eq`: let `T` be an affine
  `K`-torus and `L/K` a finite Galois subextension of `Ω/K`. Suppose
  `[L : K]` is a unit of the valuation ring `sepClosureIntegers F` and
  `Res_{L/K}(T_L)` is an induced torus. Then for every `r > 0` the norm
  maps `localTorusFiltration` of `Res_{L/K}(T_L)` at depth `r` onto that
  of `T`. Tameness is not assumed here, only these consequences of it.
- `weaklyInducedTorusPositiveNormCoverage`: the target proposition.

## Proof

**Hypotheses from weak inducedness.** `IsWeaklyInducedTorus F T`
provides `L` with `FiniteDimensional K L`, the tameness predicate
`IsTamelyRamifiedOverUnramifiedClosure F L`, and inducedness of `T_L`.

- `L/K` is Galois by `isGalois_of_isTamelyRamified`
  (`Langlands.Geometry.Building.TorusFiltration.TameGalois`). This is
  needed to form `GaloisNorm.norm`.
- The residue characteristic does not divide `[L : K]`
  (`not_dvd_finrank_of_tame`). So `[L : K]` is a unit in
  `sepClosureIntegers F` (`isUnit_natCast_sepClosureIntegers`).
- `T_L` is a torus (`IsTorus.baseChange`). It is therefore affine
  (`SplittingAssembly.isAffine_of_isTorus`) and smooth (`IsTorus.smooth`),
  hence locally of finite type. These are the instances that
  `GaloisNorm.norm` and `AffineWeil.unit` require.
- `Res_{L/K}(T_L)` is induced by
  `AffineWeil.isInducedTorus_commGroupScheme_of_isInduced`
  (`Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity`). This
  uses that `L/K` is finite and separable.

**Inclusion.** A homomorphism of tori maps each depth-`r` filtration
subgroup into the corresponding subgroup of the target
(`map_localTorusFiltration_le`). Applied to the norm, this gives
`⊆`.

**Surjectivity.** Let `t` lie in `localTorusFiltration F T hT r`, and
write `d = [L : K]`.

1. At positive depth, `localTorusFiltration` is the intersection of the
   Iwahori-type subgroup with `localGeometricCharacterCongruence F T r`
   (`localTorusFiltrationAtSplitting`, unfolded at `r ≠ 0`). So `t` lies
   in this congruence subgroup: `ν(χ(t) − 1) ≥ r` for every character
   `χ` of `T_Ω`.
2. Since `d` is a unit of `sepClosureIntegers F`,
   `exists_pow_eq_of_mem_localGeometricCharacterCongruence`
   (`Langlands.Geometry.Building.TorusFiltration.PrincipalRootPoints`)
   gives `y` in the same congruence subgroup with `y ^ d = t`.
3. Let `η = AffineWeil.unit K L T.toGrp : T → Res_{L/K}(T_L)` be the
   unit of scalar extension and Weil restriction, and set `x = η(y)`.
   Homomorphisms preserve the geometric character congruence
   (`map_extendedCharacterCongruence_le`), so `x` lies in
   `localGeometricCharacterCongruence F S r`. Since `S` is induced, at
   positive depth its filtration subgroup is exactly this congruence
   subgroup (`localTorusFiltrationAtSplitting_eq_geometric_of_induced`).
   So `x` lies in `localTorusFiltration F S _ r`.
4. The norm of an extended point is its `d`-th power
   (`GaloisNorm.unit_norm_rationalPoints`,
   `Langlands.GroupScheme.Torus.GaloisNormUnit`). Hence
   `N(x) = N(η(y)) = y ^ d = t`.

The Iwahori-type condition is never needed for `y`. Only the
character congruence of `y` is used, and inducedness of `S` removes the
Iwahori-type condition on that side.

## Comparison with the source

Kaletha and Prasad prove surjectivity cohomologically. Over `L` the norm
is surjective on filtration subgroups. They show that the
`Θ_{L/K}`-cohomology of the kernel vanishes, because multiplication by
`|Θ_{L/K}|` is invertible on it. The Lean proof uses a different route:
the norm composed with the unit is the `d`-th power map, and the
geometric character congruence subgroup
`localGeometricCharacterCongruence F T r` of `T(K)` is `d`-divisible
inside itself. The root `y` of step 2 is taken in this subgroup, which
contains `localTorusFiltration F T hT r`. Its image `η(y)` lies in the
standard subgroup of the induced source `S` (step 3). Divisibility of
the standard subgroup `localTorusFiltration F T hT r` itself is not
used. This is close to the divisibility argument that ends the proof of
Kaletha–Prasad, Proposition B.6.4 (printed p. 671). Divisibility is
proved at the level of character values, by taking principal `d`-th roots
in `Ω` and descending them by Galois equivariance. No completion,
integral model or graded piece is used.
