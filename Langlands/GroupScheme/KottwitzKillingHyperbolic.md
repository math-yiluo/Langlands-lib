# Hyperbolic summands from an integral adjoint grading

`KottwitzHilbert.killing_hyperbolic` concerns a finite-dimensional Lie
algebra $L$ over a field $K$ of characteristic zero. Its solvable radical
is central. Suppose the eigenspaces $W_n$ of $\operatorname{ad}(x)$
for $n\in\mathbb Z$ span $L$. Write $Z=W_0$, and take $P$ and $N$ to
be the sums of the strictly positive and strictly negative weight spaces.
The conclusion gives linear coordinates on $L$ in which its Killing
self-pairing is

$$
(z,p,\ell)\longmapsto B(z,z)+2\ell(p),
\qquad (z,p,\ell)\in Z\times P\times P^\vee.
$$

Here $B$ is the ambient Killing form. Its restriction to $Z$ may be singular.
This is the linear algebra behind the split-torus reduction in
`KottwitzKillingZeroWeight`.

For $y\in W_m$ and $z\in W_n$, invariance gives
$m B(y,z)=-n B(y,z)$. Hence the pairing vanishes if $m+n\ne 0$.
`one_side` extends these vanishings using kernels of the linear maps
obtained by fixing either argument of $B$. Thus each of $P$ and $N$ is
totally isotropic and orthogonal to $Z$. Independence of eigenspaces
also makes each disjoint from $Z$. Cartan's criterion in the form
`LieAlgebra.killingCompl_top_le_radical` puts the kernel of $B$ in the
solvable radical, hence in the center and therefore in $Z$.

The proof of `hyperbolic_pair` works for a symmetric form with just these
properties and $Z+P+N=L$. If an element of $P$ pairs trivially with $N$,
it pairs trivially with all of $L$, so it lies in $P\cap Z=0$.
Interchanging $P$ and $N$ gives the other injection into the dual of the
opposite space. The two dimension inequalities make $N\to P^\vee$ an
isomorphism. Pairing a relation $z+p+n=0$ with $P$ now forces $n=0$,
and disjointness forces $p=z=0$. Thus addition gives linear coordinates.
Replacing $n$ by its functional on $P$ and expanding $B$ gives the formula.
