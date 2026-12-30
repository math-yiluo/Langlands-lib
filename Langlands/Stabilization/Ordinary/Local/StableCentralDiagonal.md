# The stable diagonal on restricted unstable tests

`StableCentralDiagonalStatement` derives (3.7) from the stable
expansion and elliptic comparison inputs in the case $M'=M^*$ of
Arthur, *A stable trace formula III*, §3, pp. 35–36. It includes
the comparison with a second function on pp. 37–38. In the
central case the test restriction in this argument follows from
membership in $\mathcal H^0_{\mathrm{uns}}$ on p. 28, given the
parabolic span of `ParabolicGermTestsStatement`.

## Assumptions

Over a nonarchimedean local field of characteristic zero take
a proper Levi $M$ of $X$, a triplet, stable inputs $S$, a local
system $B$ and germ centres $D,U$ on $M,X$. Use the hypotheses
of `EllipticUnipotentStableGermSupportStatement`. They include
row laws and Levi covers with finite ambient cover, stable
regular descent at the ambient-regular images in the cover of
$M$, and local induction for stability and stable germs. Assume
vanishing on unstable elliptic tests at points elliptic in $M$
and regular in $X$, modelled on Arthur, *On the transfer of
distributions. Weighted orbital integrals*, §10, Proposition
10.3(b), pp. 102–104. Assume `S.Equisingular B` and generation
of the stable distributions at $D$ by
`cuspidalStabilityGenerators`.

Write $E$ for `S.integral B`, $p$ for the ordinary Shalika
projection at $D$, and $s_i$ for stable regular rows. Take the
weighted expansion on stable equisingular inputs with diagonal
$E\circ p$, finite intermediate sum indexed by the specified
stable germ terms and ambient germ $g$ at $U$.

## Conclusion

The stable distribution space $W$ over the fibre of $D$ is
finite dimensional. A linear map to Levi tests represents
$E(-)(f)$ on $W$ for every ambient quotient test $f$.
Suppose now that $f$ lies in the stable kernel of $X$ for
$S$ and agrees as a germ at $U$ with an elliptic test.
Then the representation extends to nearby ambient-regular
stable rows at $D$. On those rows $g(s_i)(f)=0$ and
\[
 E(s_i)(f)=E(p(s_i))(f)=
   \sum_j [p(s_i)]_{b,j}\,E(b_j)(f)
\]
for any finite basis $b$ of $W$. Agreement with a Levi
quotient test on nearby rows is equivalent to agreement on
$W$. This includes the analogous equivalence for vanishing.
The neighbourhoods can depend on the tests.

If nearby permitted parameter fibres are stable equisingular
classes admitting orbit representatives, top vanishing and
the projection identity also hold eventually on the filter
of stable equisingular inputs. The regular assertions do not
require this additional fibre hypothesis.
