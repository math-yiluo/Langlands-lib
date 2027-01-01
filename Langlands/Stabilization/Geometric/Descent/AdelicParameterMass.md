# Matched parameter sums for a measured elliptic coefficient

This is a conditional comparison of the rational part of the calculation in Arthur, *A stable trace formula II. Global descent formulas*, §6 (6.6)–(6.9), with the rational masses in the descent formula (2.8). It applies to a noncentral label in the distribution basis, with a quotient whose derived group is simply connected. The number field has underlying type in universe zero as in `Parameter.MatchedPair.rational`.

`MeasuredOrbit.AdelicParameters` chooses one rational anchor $d$ in each adelic class $a$ in the image of the localization fibre. Whenever $d$ admits a bounded representative, there is a family of matched descendant parameters, each with its transfer identity on the coefficient support, and with only finitely many nonzero reference contributions. The function `row` sums their ambient terms and assigns zero to a class whose anchor has no bounded representative. By `RationalTerm.sum_family`, the active row is also the sum over rational classes $z$ in that adelic orbit of the phase-weighted parameter sums.

The additional condition `Matches` identifies the latter sum at each $z$ with the endoscopic unipotent expression of a measured presentation at the corresponding rational index. It is a local condition on these contributions. No equality with the total ambient elliptic coefficient is built into it. In particular the existence of a matching family and the identification of the ambient rows with an endoscopic expansion are separate issues.

Given `MassLabel`, comparison on smaller groups and the lifting of nonzero weights, `matches_iff` reduces this test to the existence of one such presentation at each $z$. Indeed, a bounded representative at one anchor supplies lifts throughout its block by `BoundedRep.of_adelicClass`, and the cover in `MassLabel` then provides presentations. `MassLabel.eq_endoscopic` identifies all their unipotent expressions with the same rational mass. Here the proof uses the descendant level, raw unipotent projection and dimension theorems.

In an inactive block, a bounded lift anywhere would yield a lift at the anchor, so every rational mass vanishes. Thus `row_eq_mass` identifies both active and inactive rows with the corresponding sums of class masses. The regrouping of the finite class expansion gives finite support of `row` and

$$
  a_{\mathrm{ell}}(e)=\sum_a \operatorname{row}(a).
$$

Finally `eventually_sum` obtains the lifting hypothesis for all sufficiently large $S$ from `RationalFibre.eventually_boundedRep`, using the supplied levels of the raw families. Its bound can be taken uniformly for the extension.
