# Rational Borel models with induced centre for unramified similitude groups

This file states the proposition
`Langlands.BaseChange.Unitary.UnramifiedSimilitudeInducedCenterModels`
and does not prove it.

## Statement

Let `D : UnramifiedSimilitudeDatum F n` be an unramified similitude datum over a
characteristic-zero nonarchimedean local field \(F\) (see
[UnramifiedSimilitude](UnramifiedSimilitude.md)), with base similitude group `D.base.G` over
\(F\) and upper similitude group `D.upper.G` over the unramified étale algebra
`D.extension.L`. The proposition says that each of the following Borel data (see
[SimilitudePrincipalSeries](SimilitudePrincipalSeries.md)) is the Borel data of a
`RationalBorelModel` with induced centre (`HasInducedCenter`, see
[SimilitudeUnitaryIrreducibility](SimilitudeUnitaryIrreducibility.md)) over some
nonarchimedean local field `k` in the universe of the group:

1. `D.base.principalSeriesBorel`, the upper triangular Borel data of the base group;
2. `D.upper.principalSeriesBorel`, the upper triangular Borel data of the upper group;
3. `D.base.standardLeviPrincipalSeriesBorel P` for every standard Levi shape `P`;
4. `D.upper.standardLeviPrincipalSeriesBorel P` for every standard Levi shape `P`.

The field `k` is not required to be `F` itself because a `RationalBorelModel` takes its field
and its group in one universe, while the universes of \(F\) and of the matrix groups of `D` are
independent. A copy of \(F\) transported to the universe of the group serves as `k`.

## Mathematical origin

This is a derived statement: it records that the explicit matrix groups are the rational
points of unramified connected reductive groups with induced centre, with their standard Borel
pairs and hyperspecial levels.

- The base group is the unitary similitude group \(\mathrm{GU}_n\) of the antidiagonal
  Hermitian form for the unramified quadratic algebra `D.base.M` over \(F\) (in the split case
  \(\mathrm{GL}_n\times\mathbb G_m\)). The upper group is the Weil restriction from the
  étale algebra `D.extension.L` to \(F\) of the corresponding group. In both cases the
  standard lattice of integral matrix coordinates is self-dual for the form, so the integral
  matrix coordinates define a smooth group scheme over the integers with reductive reduction,
  whose integral points are the level `C.K`; the upper triangular and diagonal subgroups give
  the Borel subgroup and maximal torus of the generic and special fibres.
- The centres are induced tori: for \(\mathrm{GU}_n\) the centre is the restriction of scalars
  of the multiplicative group of the quadratic algebra, and Weil restriction along an étale
  algebra preserves induced tori. A standard Levi subgroup is a product of general linear
  groups over the coefficient algebra and a smaller similitude group (or a free multiplier
  torus), whose centre is a product of multiplicative groups, restrictions of scalars of
  multiplicative groups and the centre of the remaining similitude factor.

Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33 (1979), part 1:
§1.10, pp. 36–37 (PDF pp. 40–41), constructs hyperspecial points for quasi-split groups split
over an unramified extension, and §3.8.1, p. 55 (PDF p. 59), characterizes hyperspecial
subgroups as the integral points of smooth group schemes over the integers with generic fibre
\(G\) and reductive reduction. These are the integral models required by `RationalBorelModel`.
