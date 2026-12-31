# From a separable twisted norm to a measured Lie row

`signedNormRows` proves [SignedNormRowsStatement](SignedNormRows.md).

## Descent of separability

`SignedNormRows.restrict` descends separability from $E$ to $F$ for an element
$z$ of a finite-dimensional $F$-algebra with compatible $E$-algebra structure.
The proof works for noncommutative algebras, including matrix rings. Suppose
the $F$-minimal polynomial divides $p^n$. Then $p^n$ annihilates $z$ and the
$E$-minimal polynomial divides the $n$-th power of the image of $p$ over $E$.
By squarefreeness it divides the image of $p$ itself. Evaluation commutes with
coefficient extension, so $p$ annihilates $z$ and the $F$-minimal polynomial
divides $p$. This proves radicality, hence squarefreeness since the polynomial
is nonzero. Characteristic zero gives separability.

## The square of a fixed representative

Restrict the chart to an open neighborhood of zero where its image lies in
$V$, the exponential formula holds, and $i(v)$ lies in the convergence ball.
For matrices use the entrywise maximum norm and ultrametric submultiplicativity.
Apply [signedTransferRows](SignedTransferRowsProof.md) to this chart to get
the neighborhood $U$ before choosing the class system or the scales.
At a point of $U$ satisfying the relation $N$, the class system gives a
representative $y$ with $z=\iota(e(v))=j^{-1}y\theta(j)$. Since $z$ is fixed
and $\theta$ is involutive, applying $\theta$ to this expression for $z$ and
multiplying gives

$$
 z^2=(j^{-1}y\theta(j))(\theta(j)^{-1}\theta(y)j)=j^{-1}y\theta(y)j.
$$

Descend separability of the norm matrix to $F$ and transport it by the
conjugating algebra automorphism. Since the matrix of $z$ is $\exp(i(v))$,
[exponentialAlgebra](ExponentialAlgebraProof.md) with exponent two gives
separability of $i(v)$. Its minimal polynomial supplies the separable
annihilator required by `signedTransferRows`.

## Measured rows and the original chart

Use the rows from that theorem unchanged. For $q_\ell$ equal to
`dilationRadius` at $t_\ell$, the term indexed by $y$ retains the weight
$T.\mathrm{factor}(\gamma,y)/(\delta\,s\,q_\ell^d)$. The chart restriction
agrees with $e$ on $U$, so the same indices describe the classes meeting
$\iota(e(U))$ and the same orbits give the unique membership criterion at
$v$ whenever $t_\ell^2v\in U$.

Finally fix a test $\varphi$. By `GermDilation.small` the supports of its
dilations eventually lie in the restricted source. The zero extension along
the original chart also satisfies `InChart` on the restriction, since the
inverse image of every point of its support belongs to the support of the
Lie test. Hence `chartTransport_eq` identifies the two transports and the
two tensor lifts. The matching identity on the original tests has the same
multiplier $s((q_\ell^2)^r)^{-1}$ for $\dim_F X=d+r$, eventually for all
$\gamma$ at once.
