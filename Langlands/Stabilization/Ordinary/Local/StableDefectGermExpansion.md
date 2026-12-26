# Stable diagonal expansion on unstable tests

`StableDefectGermExpansionStatement` is a conditional step for the stable
source Levi case of Arthur, *A stable trace formula III*, §3. The setup on
p. 34 leads to the ambient and proper Levi sums (3.5) and (3.6) on p. 35.
Removing the ambient term and the strictly intermediate terms gives (3.7)
on p. 36. The comparison with singular evaluations is on pp. 37–38.

## Data and hypotheses

Work over a nonarchimedean local field of characteristic zero with a source
Levi $M$ of $X$, inner triplet and `StableInputs` $S$. In the ordinary case
use the identity twist. Write $E=S.\mathrm{integral}(Z)$ for the invariant
weighted row minus the smaller stable terms on transfers with the centre
coefficients of `stableWeighted`, for a fixed system $Z$. The invariant
recursion, endoscopic data, transfers and smaller rows are inputs to this
construction. Use the fixed source Haar coordinates. Both stable sources
have trivial character and coherent measures on the neutral tori. A stable
row $r_i$ sums the `Source.normalized` evaluations over rational orbit
representatives in the stable class with coefficient one, using the
square-root discriminant and the neutral quotient measure. The stable
kernel $K$ on $X$ is the common kernel of its stable rows on the invariant
test quotient.

Let $D,U$ be germ centres of $M,X$. Assume `D.Expansion` on stable
equisingular distributions near $D$, with top map $g$ supported over the
ambient parameter and finite intermediate sum $J$. With $u=D.\mathrm{ordinary}$
this gives, for each fixed quotient test $f$, eventually

$$ E(\delta)(f)=g(\delta)(f)+E(u(\delta))(f)+J(\delta)(f). $$

Each `StableGermTerm` in $J$ composes a selected lower germ with an upper
stable weighted row at $Z$. It specifies a prior triplet for the lower map,
a strictly larger Levi for the upper map, compatible stable data and the
required domain inclusion. Assume `LocalInductionHypotheses` for both
`StabilityAssertion P` and `StableGermAssertion Q`. For the selected data
these give weighted stability and stable geometric values of the germs,
respectively, at prior triplets and strictly larger Levis. The argument
uses the former at larger Levis and the latter at prior triplets. No
current-pair stability, regular comparison or global theorem is used.

## Conclusions

The intermediate sum is eventually stable on the specified domain. Let $B$
be the stable geometric distributions over the full fibre of $D$. This space
is finite dimensional. A single linear lift $\varepsilon$ from ambient
quotient tests to actual Levi tests realizes $E(\delta)(f)$ by evaluation
at $\delta$ for all $\delta\in B$ and all $f$.

For $f\in K$, along ambient regular indices near $D$, the following holds
eventually for each finite basis $b$ of $B$.

$$ r_i([\varepsilon f])=E(r_i)(f)-g(r_i)(f)
   =\sum_j [u(r_i)]_{b,j}\,E(b_j)(f). $$

Any Levi quotient test realizes this difference eventually exactly when it
has the prescribed evaluations on $B$. If $g(r_i)(f)$ vanishes eventually,
the displayed formula becomes the diagonal expansion of $E(r_i)(f)$ itself,
and eventual vanishing of this row is equivalent to vanishing of $E(\delta)(f)$
for every $\delta\in B$.

This result leaves the weighted expansion, the induction premises and the
vanishing of (3.5) to be established in applications. Its stable source data
cover the inner stable row. It does not assert the separate expansion on
an arbitrary auxiliary endoscopic Levi.
