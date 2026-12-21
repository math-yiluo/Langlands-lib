# Comparing the local and global prime bounds

`Langlands.Stabilization.Conventions.primeBounds` proves
`PrimeBoundsStatement`. The [statement](PrimeBounds.md) records the
normalizations in Waldspurger §4.3, printed p. 48, and Mœglin–Waldspurger
I.6.1 (Hyp), printed p. 157, VI.1.1, printed p. 592, VI.1.10(3), printed
p. 605, and VII.2.1, printed p. 774.

## The maximum exists

Suppose $m>0$ and $\varphi(m)\le r$. For every prime $p\mid m$, the
divisibility `Nat.totient_dvd_of_dvd` gives $p-1\mid\varphi(m)$.
Positivity gives $p\le r+1$. Euler's product identity now bounds the
entire set in the supremum by a number independent of $m$,
\[
 m\le m\prod_{p\mid m}(p-1)=\varphi(m)\prod_{p\mid m}p
   \le r\prod_{i=1}^{r+1}i.
\]
Here the first two products run over distinct primes. If $r>0$ the set
contains $1$, so `Nat.sSup_mem` gives attainment and `le_csSup` gives
maximality. At rank zero, positivity of the totient makes the set empty,
whose natural-number supremum is zero.

## The degree and the exact exclusions

Write $D=[k_v:\mathbf Q_p]$, $e$ for the absolute ramification index,
$f$ for the residue degree and $N=\max(\psi(r),d)$ for the group bound.
Monotonicity of $n\mapsto nD+1$ gives the dimension and totient tests
from $ND+1<p$. For the converse `mwLargePrime_iff` uses the dimension
test when $\psi(r)\le d$ and evaluates the totient test at the maximum
otherwise, with the empty case handled by `waldspurgerPsi_zero`.

The completion's `ramificationIndex_mul_residueDegree` gives $D=ef$.
Positivity of $f$ gives $e\le D$, so the two global inequalities imply
$Ne+1<p$. Negating the global pair yields exactly the upper bound
$p\le\max(5,Nef+1)$ on the primes satisfying only the local hypothesis.

For the nonzero rational values $B$, `mwNumericalExceptions_finite`
applies `Langlands.Endoscopy.Weighted.uniformFiniteException` to the
singleton $\{N\}$ and the scales $B$. Any place failing a numerical test
lies in the resulting finite set, hence the actual set of failures is
finite. Its union with $S$ satisfies every test outside by construction.
Every qualifying superset of $S$ must contain each failure, proving
leastness without imposing the uniform cutoff on the answer.
