# Parahoric averaging with common lower Levi tests

`Facet.AveragingStatement` formulates the change of test in Waldspurger,
*Endoscopie et changement de caractéristique, intégrales orbitales
pondérées*, Lemma 5.5, in two realizations of a common datum. The
finite sum formulation comes from the direct sum of test spaces in §5.1.
The integral and the inflation of a test are those of §5.2 with the
normalizations below. This module states the result.

## Inputs

Let \(S\subseteq R\) denote the roots of a rational Levi \(M\) in the
ambient group \(G\). Both are indexed in one absolute datum. In each
field a `Realization` specifies charts, an embedding of \(M\) in \(G\),
and compatible torus and tangent coordinates. The enumeration of the
rational parabolics with this Levi includes their Iwasawa coverings.
The two ambient charts use the same root-vector words and realize
the same `Transport`, including the permutations, valuation shifts and
leading units of descent. The fields have common finite residue field
\(k\). The prime bound is `WaldspurgerGood N (ringChar k)` with
\(\operatorname{rank} X^*\le N\).

The heights are in valuation units at the common position \(v_0\).
`Chart.Base` specifies the special position by the normalizer lifting
condition and the full fixer by preservation of the geometric depth
bounds and zero character valuations. The invariant frame `e` supplies
the relative Euclidean volumes via `Chart.project`. The character
evaluation maps for \(M\) are assumed bijective.

At a rational position \(v\), `Realization.At` identifies the compact
subgroup with the full fixer and gives its surjection onto the common
finite group `Z.H`. The two actions on the common grade must agree with
conjugation via the actual reductions, at all depths. At the chosen
rational depth \(d\) the grade is finite. The proposition uses these
geometric assumptions also when a denominator is divisible by the
residue characteristic. It makes no claim here about constructing the
geometric inputs at such positions.

## Change of test

Write \(\operatorname{rea}\phi\) for `Chart.Coordinates.inflate`, the
pullback of the test under the coordinate reduction on the lattice,
extended by zero off the lattice. By `Residual.average`,
\[
 \bar\phi(a)=\frac1{|Z.H|}\sum_{h\in Z.H}\phi(h\cdot a).
\]
The surjection has equal-mass fibres for Haar measure on the compact,
so this is the residual version of normalized compact averaging.

The conclusion chooses a finite list of `Correction` data common to
both fields. Each entry consists of a scalar \(c_j\), a root set
\(S\subseteq U_j\subsetneq R\) with the restriction of transport,
and a finite grade test \(\psi_j\) at a fixed position and depth for
that subsystem. `Realization.Lower` realizes this entry by a rational
Levi \(L_j\) of \(G\) containing the specified \(M\) with both embeddings
and the actual coordinate restrictions. `Lower.term` packages this
as a `LeviTerm`. For the model of \(L_j\) the integral subgroup is
\(L_j(F)\cap G(F)_{v_0}\).

In each field the equality in `Realization.At.Expands` is
\[
 J_M^G(X,\operatorname{rea}\bar\phi)
   -J_M^G(X,\operatorname{rea}\phi)
 =\sum_j c_j J_M^{L_j}(X,\operatorname{rea}\psi_j).
\]
The groups, coefficients and tests are chosen before \(X\). Here \(X\)
is any rational Lie vector of \(M\) geometrically conjugate in \(M\)
to a toral vector nonzero on every root of \(R\). All terms use its
images under the specified embeddings. The hypothesis supplies ambient
stabilizer containment and an `OrbitMeasure`. The conclusion supplies
the analogous data for the lower terms. All integrals use the Arthur
hull weight of `Chart.integral`, with the model compact and largest
compact of the stabilizer each given mass one in their respective groups.
`Lower.value` uses the projection to the relative space for \(S,U_j\).

Pairing the two identities gives a linear combination of pairs with
the same coefficients. There is no hypothesis or conclusion equating
orbital integrals across the fields. With no proper intermediate Levi
the sum must be empty and the change of test has zero effect.
