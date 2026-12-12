# Rational maps for a contravariant Dieudonné realization

For a supplied `DieudonneRealization`, `DieudonneRealization.rationalMap`
sends a rational morphism of \(p\)-divisible towers \(G\to H\) to a
Witt-fraction-linear map from the isocrystal of \(H\) to that of \(G\).
The integral map on morphisms is the scalar extension of the realized
Dieudonné map. Tensoring that map extends it to rational morphisms
using the embedding \(\mathbb Q_p\to\operatorname{Frac}(W(k))\) lifting
the integral scalar map.

The scalar embedding is fixed by Witt Frobenius. This follows on
\(\mathbb Z_p\) from the map \(W(\mathbb F_p)\to W(k)\) and on
\(\mathbb Q_p\) by the fraction field property. It follows that the
extended maps intertwine Frobenius. Identity and reversed composition
are checked on pure tensors, so `DieudonneRealization.rationalIso`
assigns an isomorphism of isocrystals to a tower quasi-isogeny.

The construction extends the contravariant morphism comparison in
Waterhouse, *Abelian varieties over finite fields*, §1.2, pp. 524–525,
to the rational spaces.
[Published article](https://www.numdam.org/articles/10.24033/asens.1183/)
