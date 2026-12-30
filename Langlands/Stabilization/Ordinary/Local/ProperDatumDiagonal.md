# The stable diagonal for one proper endoscopic datum of a Levi

`ProperDatumDiagonalStatement` gives a local representation and a
criterion for recovering singular values in the case $M'\ne M^*$.
The subtraction defining $S$ comes from Arthur, *A stable trace
formula I*, §6, (6.2)–(6.3), pp. 83–84. The model for the diagonal,
its representation by a stable orbital integral and comparison
with a second function is *A stable trace formula III*, §3, (3.7)
and the argument on pp. 36–38. The construction here is a
conditional local deduction using factorization through transfer.
It does not give the global patching or cuspidality on pp. 37–38.

## Data and representation

Over a nonarchimedean local field of characteristic zero take a
source Levi $L$ of $X$ with space $M$, an inner triplet $t$ and
`ComparisonInputs` $C$. In particular `C.descends` requires that
the individual weighted integrals sum to zero on tuples of stable
geometric distributions whose transfers sum to zero. This is an
extra hypothesis beyond the row expansions. Fix a germ centre $D$
on $M$ and a Levi datum $e$ in $C$ with noncentral parameter.
On the auxiliary stable space of $e$ take stable fibres $P$ and
a parameter map $d$ satisfying `FibreGermMap`. This includes
determination by the transfer rows, continuity, closedness,
finite fibres and compatibility on matching pairs.

Write $A$ for the auxiliary tests, $q$ for their stable parameter,
$V=d^{-1}\{D.c\}$ and $\Omega$ for the inverse image of the
equisingular values of $L$ at $D$. Let $H$ be the filter of
regular rows approaching $V$. Put $B=\texttt{geometricAt}(A,H)$,
the annihilator of tests vanishing as germs, and let $p$ be the
Shalika projection there. Write $S$ for `properDatumIntegral`,
the invariant integral on the transferred input minus the
individual endoscopic integral.

Then $B=\bigvee_{c\in V}P.\mathrm{over}(c)$, and there is a
linear map $\varepsilon$ from the ambient test quotient to actual
auxiliary tests such that for every $f$ and every $\delta\in B$
\[
  \delta([\varepsilon f])=S(\delta)(f).
\]
The construction uses finite dimensionality at the **source**
centre $D$. No finite-dimensionality hypothesis on $B$ is needed.

## Diagonal and recovery

Fix $f$. Let $K$ be `equisingularNear` at $V$ with support in
$\Omega$, and restrict $H$ to $q^{-1}\Omega$ to obtain $R$.
Assume a `WeightedExpansion` on $K$ with diagonal $S\circ p$ and
top $h$ supported at an ambient centre $U$. Assume further that
$h(\delta)(f)=0$ eventually on $K$. For instance, induced support
as in `ProperDatumEllipticSupportStatement` suffices if $f$
annihilates the corresponding induced subspace.

* Eventually on $K$, $S(\delta)(f)=S(p\delta)(f)=\delta([\varepsilon f])$.
  Near each $c\in V$, for each allowed parameter $a\in\Omega$,
  the representation holds on the entire stable fibre over $a$.
* For any finite basis $b$ of $B$, eventually on $R$ the value
  $S(A.\mathrm{eval}(j))(f)$ is the sum of $S(b_k)(f)$ times the
  respective coordinates of $p(A.\mathrm{eval}(j))$ in $b$.
* If $q^{-1}\Omega$ detects vanishing of germs on $H$, a quotient
  test $u$ agrees with $S(-)(f)$ eventually on the rows of $R$
  if and only if it agrees on all of $B$.

The eventual assertions allow the neighbourhood to depend on the
test. Detection is required only for the last equivalence.
