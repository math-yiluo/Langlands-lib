# Stable Levi restriction from induced regular sums

Arthur, *A stable trace formula. I. General expansions*, §1, pp. 21–22,
describes the closed span of regular stable orbital integrals, the
normalization (1.6) and induction by the pairing (1.7). The following
criterion relates these constructions to the stable restriction
condition used in the unipotent flag formula.

For a Levi induction $I$ and a strongly regular stable class $\delta$
of the Levi, `pullRegularSum` is the ambient linear form
$$
  P_\delta =
    \sum_{c\in\delta}\sum_{q\,:\,I.\mathrm{ind}\Gamma(e_c,q)\ne0}
      I.\mathrm{ind}\Gamma(e_c,q),
  \qquad e_c=I.M.D.\mathrm{orbital}(c).
$$
The inner sum ranges over the finitely many supported ambient parts.
Both sums use the basis normalization.

`LeviStableRestrictionStatement` assumes `UnipotentInductionStatement`,
`OrbitalRegularityStatement`, `RegularConjugationStatement` and
`OrbitalInnerInvarianceStatement`. Fix a unipotent ambient part $p$.
Assume semisimple support for $I$, regular orbital normalizations for
both groups, and equality of the ambient test submodule with the Hecke
space for the indicated archimedean compact.

For every constant term $g$ of $f$, the regular stable sum at $\delta$
on $g$ equals $P_\delta(f)$. This holds for the constant term relation
of $I$ without choosing a linear representative.

`StableRestriction p` requires a stably null constant term for every
stably null test and concentration of the induced unipotent basis on
$p$. Under the stated hypotheses each of the following is equivalent
to that condition.

* Every constant term of a stably null test is stably null.
* Given any fixed set $R$ of regular stable Levi classes whose sums
  detect stable nullity, each $P_\delta$ for $\delta\in R$ can be
  interpolated on every finite-dimensional ambient test subspace by a
  finite linear combination of ambient regular stable sums.
* All the $P_\delta$ belong to the pointwise closed span of the ambient
  regular stable sums on tests.

When stable restriction holds, the projection of induction of any
stable Levi basis vector to $p$ belongs to the ambient stable unipotent
space `SDunip`. Under `StableSpan`, each nonzero coordinate in the
extended endoscopic basis on this part has its index in `Δunip`. This
is one direction of stable support. The criterion leaves the required
orbital comparisons for a given induction to be established.
