# Finite evaluation in the compact picture

`MainDiagram.CompactCoefficientsStatement` is a criterion for the
meromorphic families in Steps 1–3 of Theorem 6.5.1 in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, pp. 114–116. It
explains how tests on values of induced sections give tests against
arbitrary algebraic linear forms in the compact charts.

Consider two series $Y,Z$ of normalized inductions on a common compact
open subgroup $K$, with any parameter set and reference point $o$. Fix a
section $f$ of $Y_o$. There are finitely many $k_i\in K$ such that for
each linear form $l$ on $Z_o$ there are linear forms $\omega_i$ on the
inducing space of $Z$ satisfying
$$
  l\bigl(C^Z_{s,o} T C^Y_{o,s} f\bigr) =
    \sum_i\omega_i\bigl((T C^Y_{o,s} f)(k_i)\bigr).
$$
Here $C$ denotes change of parameter in the compact picture. The formula
holds for all $s$ and every intertwiner $T:Y_s\to Z_s$ with the same
points and forms. Smoothness gives a finite $K$-orbit of $f$. This is
why no admissibility condition appears.

For a `CompactDiagram` over the complex line, assume `Series.ClearedValues`
for the maximal arrow and the dotted bottom arrow separately. For each
arrow there is a common entire denominator, nonzero somewhere. Each scalar
point evaluation on $K$ of the image of a flat section agrees off the zeros
with an entire numerator divided by this denominator. The two denominators
may differ and the values at their zeros are unrestricted.

The composites with the inclusions then satisfy `Charts.RawRegular` for
the pair of arrows as given, before division by the normalizing scalars.
This means meromorphy of all chart coefficients on the complex plane and
continuity on a single punctured neighborhood of zero for both composites
and all tests. The criterion does not supply the two denominators.
