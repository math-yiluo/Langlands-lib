# Signed transfer rows from the norms of the group representatives

`SignedNormRowsStatement` gives the conclusion of `SignedTransferRowsStatement`
under local chart hypotheses and a separability condition on the original
representatives. Use the same topological and norm assumptions on the finite
extension $E/F$ of characteristic-zero nonarchimedean local fields. Write
$G=\mathrm{GL}_{n+1}(E)$, $\theta$ for the signed twist from an involutive
$F$-automorphism, $H$ for its fixed group, and $X$ for the skew matrices. The
continuous action on $X$ is by conjugation. The maps $\iota$ and $i$ include
$H$ and $X$ into $G$ and the matrix algebra, respectively.

Take regular Haar measure on $G$, two-sided Haar measure on $H$, a test $u$
of integral one on $G$ and a tensor map $P$ satisfying `TwistedFibers` over
$V$ with factor $\delta=|2|_F^{\dim_F(X_1\times X_2)}$. Here $X_1,X_2$ are
the moving upper and lower spaces and absolute values denote Haar moduli.
Assume the open partial homeomorphism $e$ is defined at zero and that
$e(v)\in V$ and $\iota(e(v))=\exp(i(v))$ hold near zero.

There is one open neighborhood $U$ of zero in the chart source for all
normalized transfer data $T$ forming a class system for a relation $N$ with
**separable norm matrices**. For each representative $y$, the minimal
polynomial of $y\theta(y)$ over $E$ must be separable. Take $d+r=\dim_F X$,
a fixed $s\in\mathbb C^\times$, and a sequence $t_l\in F^\times$ tending to zero.
For each $l,\gamma$ there is a measured Lie row $R_{l,\gamma}$ indexed by the
representatives whose twisted classes meet $\iota(e(U))$. Each term at $x$
has $t_l^2x\in U$, with $\iota(e(t_l^2x))$ twisted conjugate to its
representative $y$, and weight

$$\frac{T.\mathrm{factor}(\gamma,y)}{\delta\,s\,|t_l|_F^d}.$$

For $t_l^2v\in U$, the relation $N(\gamma,\iota(e(t_l^2v)))$ holds exactly
when $v$ belongs to a unique term orbit. Given a Schwartz–Bruhat test $\varphi$
on $X$, eventually for every $\gamma$ the full twisted matching sum on
`tensorLift e P u (regularDilation d (t l) φ)` equals
$s\,|t_l|_F^{-2r}R_{l,\gamma}(\varphi)$.

The specialization uses that the twisted norm on the fixed group is the
square, and twisted conjugacy induces ordinary conjugacy of norms. Separability
descends to $F$ by squarefreeness of the minimal polynomial, and
`ExponentialAlgebraStatement` recovers separability of the Lie argument.
These are local inputs to the signed transfer rows. The relation, factors,
quotient normalizations and fiber formula remain hypotheses.
