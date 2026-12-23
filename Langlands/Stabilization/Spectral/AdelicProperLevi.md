# Proper twisted Levis in the spectral comparison

The proper terms of Mœglin–Waldspurger, *Stabilisation de la formule des
traces (tordue)*, vol. II, X.5.8 and X.5.11, pp. 1217–1219, involve the
same Levi spectra in two different comparisons. `AdelicProperLevi` packages
the data for one such term at a set of places $V$.

## Rational and spectral data

`ProperLeviMap` fixes a proper rational parabolic and a rational Levi.
At the rational point $z$ giving the Levi origin in ambient coordinates,
the automorphism $\operatorname{Int}(z)\theta$ stabilizes the parabolic
and restricts to the prescribed twist on the Levi. The adelic character is
pulled back along the inclusion. Both twists have finite geometric outer
order.

The group of the Levi is that of a chosen `SphericalModel` in a
`SphericalSystem` from `Stabilization.Local.WeightedCharacters`. Its
normalized discrete datum supplies the adelic action and character to
which the Levi twist is matched. The dimension and outside levels agree.
`allowed` requires the infinitesimal character to lie in the model's
prescribed set, which in the application imposes in particular triviality
on the split component. The Hecke character must agree on all outside
double cosets with the Satake values of a `QuasiAutomorphic` family
(X.4.1, p. 1176). `Label` is the subtype of such pairs.

One supplies semi-finite discrete coefficients, the smaller-group and
transfer hypotheses of the Levi's endoscopic family, and a positive Weyl
order. The family uses the dual model and cocycle of the spherical system.
The identification of the supplied coefficients with the discrete expansion
and of the order with the relevant relative index belongs to the application.
`SpectralInduction` is X.5.10 at the specified proper Levi and level. For
the full family, at every allowed pair the projection of `d` equals the
weighted sum `family.atPair` of transferred parts.

## The inner sum after descent

The entries consist of the family at level $V$ and, only when `properOnly`
is true, one extra series. The latter has coefficient one and describes
(3) on p. 1217. `Identifies` compares the chosen data in the series and
requires the extra series to have the full Levi dual, nonidentity fixed
lifts and proper ambient endoscopic groups. The enumeration of the
parameters is supplied with the triplet presentation.

`Values` specifies the invariant Levi characters and the stable weighted
values at the ambient endoscopic parameters for a fixed test. `terms`
restricts each ordinary source row to pairs mapping to the target label.
For the extra series the target label already selects the input. The
`centralSum` in `endoscopic` uses X.4.9 (3), p. 1202. `Comparison` is the
corresponding equality with the invariant weighted character of the transfer
on individual matching source pairs. `contribution` sums over the entries
with their coefficients. It is the amount subtracted from `ordinary` for
this Levi pair, before multiplying by the inverse Weyl order. The stable
values, the local comparison and the spectral induction are inputs to the
comparison argument.
