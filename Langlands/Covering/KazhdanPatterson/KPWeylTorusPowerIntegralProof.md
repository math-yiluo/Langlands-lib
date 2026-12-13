# Haar integration over power fibres of a rational Weyl torus

`Langlands.KazhdanPatterson.kpWeylTorusPowerIntegral` proves
[`KPWeylTorusPowerIntegralStatement`](KPWeylTorusPowerIntegral.md).
Write $P(x)=x^n$ on the torus $T$, $d=|n|_F^r$ for the residue-normalized
factor, and $\mu$ for the given Haar measure. The proof derives the formula
from local change of variables, finite multiplicity and translation invariance.

## Local change of variables

Choose a regular semisimple matrix $a$ whose centralizer is $T$.
`WeylTorus.algebraUnitsEquiv` identifies $T$ with the units of the matrix
centralizer algebra $A$ of $a$. The vector space of $A$ identifies with the
kernel of the adjoint defect, so `finrank_ker_adjointDefect` gives dimension $r$.

On a compact open subgroup, `unitsAffineHaar` identifies $\mu$ in the
coordinate $q(u)=u-1$ with a constant multiple of additive Haar measure.
The map in this coordinate is $X\mapsto (1+X)^n-1$. The sum in the strict
product derivative at zero has $n$ identity terms. Characteristic zero and
$n>0$ make this derivative invertible, with determinant $n^r$.
`map_linearEquiv_residueAbsolute` gives the inverse factor $d^{-1}$ for its
pushforward. `Analysis.local_map_restrict_eq_of_hasStrictFDerivAt` gives the
same pushforward on a sufficiently small closed ball in the ultrametric
algebra norm. This ball is open and compact. Its preimage $B$ under $q$ lies
in the chosen subgroup, as does $P(B)$ because the subgroup is closed under
powers. Using the same coordinate density on both sets gives injectivity on
$B$ and
\[
 P_*((d\mu)|_B)=\mu|_{P(B)}.
\]

## Multiplicity and the regular locus

Commutativity makes $P$ a homomorphism. Its kernel $K$ is discrete by local
injectivity. Each element generates a finite subgroup, hence lies in the
largest compact open subgroup given by
`regularCentralizer_hasLargestCompactOpenSubgroup`. The kernel is closed,
so compact and therefore finite. Translation gives the local measure identity
around every point. Every nonempty fibre is a translate of $K$, so
`Analysis.map_eq_smul_restrict_range_of_locally` gives
\[
 P_*(d\mu)=\#K\,\mu|_{P(T)}.
\]

To prove conullity, `regular_polynomial` uses the resultant construction of
[`RegularLocusPolynomial`](../../BaseChange/RegularLocusPolynomial.md) in a
basis of $A$. The characteristic polynomial of the generic matrix in this
basis and its derivative have resultant computed with degree bounds $r$ and
$r-1$. Monicity makes the padded resultant equal to the ordinary one after
evaluation. It detects separability and is nonzero at $a$.
`Analysis.ae_eval_ne_zero` gives a null zero set in additive coordinates,
and `Analysis.measure_preimage_unitsVal_eq_zero` transfers this to the units.
The pushforward identity then shows $P(x)$ is regular for $d\mu$-almost every $x$.

## Integrating the fibre sum

The zero extension in the ambient sum permits discarding every term outside
$T$. Thus $g$ vanishes outside $P(T)$, using also its prescribed vanishing at
singular points. For regular $P(x)$, reindexing the remaining terms gives
$g(P(x))=\sum_{k\in K} f(kx)$. Integrating against $d\mu$ gives
$\#K\,d\int f\,d\mu$ by left invariance. The pushforward formula evaluates
the same integral as $\#K\int g\,d\mu$. Cancelling the positive cardinality
proves the asserted equality for arbitrary Haar normalization.
