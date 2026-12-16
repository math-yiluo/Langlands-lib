# Computing a period determinant by the finite Weil pairings

`AbelianScheme.complexWeilFormDegree` proves `ComplexWeilFormDegreeStatement`.
Let $M$ be the period lattice and $K$ the finite group of complex points
of the kernel of $f$. For $n>0$, write $\pi_n(y)$ for the point obtained
by exponentiating $y/n$. This homomorphism has kernel $nM$ and hits every
$n$-torsion point.

## Detecting the kernel

For a fixed $y$, the equality $f(\pi_n(y))=0$ is equivalent by finite Weil
nondegeneracy to triviality of the pairings against all $\pi_n(x)$. By the
Weil form identity and the primitivity of the exponential root of unity,
this is equivalent to $n\mid E(x,y)$ for every $x$. Either exponent sign
gives the same test. This is `WeilIndex.detect`.

Identify the dual lattice with $M$ by the chosen basis. The resulting map
$\varphi$ sending $y$ to the column of $E(-,y)$ satisfies

$$
  \pi_n(y)\in K \quad\Longleftrightarrow\quad \varphi(y)\in nM.
$$

The coordinate lemmas `coord` and `divisible` implement this passage.

## Counting classes

If $\varphi(y)=0$, take $d=|K|$ and $n=md$ for any $m>0$. Then
$d\pi_n(y)=0$, so $dy\in mdM$. Every coordinate of $y$ is divisible by
every positive $m$ and hence vanishes. This proves injectivity.

The quotient $Q=M/\varphi(M)$ is therefore finite. Take $n=|K|\,|Q|$.
For each class represented by $x$ choose $y$ such that $\varphi(y)=nx$,
which exists since $nQ=0$. The map to $K$ sends this class to $\pi_n(y)$.
The proof of `WeilIndex.card` shows that two such points agree exactly
when the two representatives differ by an element of $\varphi(M)$. It uses
injectivity of $\varphi$ and torsion freeness of $M$ to cancel in the two
directions. Every element of $K$ is killed by $n$, so it comes from a
period $y$, and the divisibility test supplies a representative $x$.

Finally `Submodule.natAbs_det_equiv` computes the cardinality of $Q$ as
the absolute determinant of $\varphi$. Its matrix is $(E(b_i,b_j))$.
`IsogenyKernelCard.finrank_eq_natCard_ker` identifies the cardinality of
$K$ with the native finite flat rank of $f$.
