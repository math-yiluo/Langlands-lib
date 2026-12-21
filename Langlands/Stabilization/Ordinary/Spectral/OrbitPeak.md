# Peaking at a finite orbit by translations

Arthur, *A stable trace formula III. Proof of the main theorems*, §4,
p. 49, uses Arthur–Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula*, chapter 2, Lemma 15.2, p. 182.
The proof below constructs the finite separating family in the
polynomial argument using translates of a single function.

## Finite interpolation

Let a finite group $W$ act on a set $X$. Fix $\nu\in X$ and a function
$g:X\to\mathbb C$ with $g(\nu)\ne 0$. Take a nonempty family of
complex coordinates $z_i$ separating points of $X$. For $J=W\sqcup W$,
$a:J\to I$ and $s\subseteq J$, `orbitMoment` is
$$
 M_{a,s}(x)=\sum_{w\in W} g(wx)\prod_{j\in s} z_{a(j)}(wx).
$$
`orbitMoment_smul` proves invariance by reindexing. The seed $g$ itself
can be arbitrary away from $\nu$.

To distinguish a point $x$ outside the orbit of $\nu$, list the
translates of $\nu$ and $x$ as $y_j$ for $j\in J$. For each $y_j\ne\nu$,
choose a coordinate separating it from $\nu$, and set
$c_j=-z_{a(j)}(y_j)$. When $y_j=\nu$, choose any coordinate and take
$c_j=1-z_{a(j)}(\nu)$. Then
$$
 p(t)=\prod_{j\in J}\big(z_{a(j)}(t)+c_j\big)
$$
is nonzero at $\nu$ and vanishes at every other point of the list.
The sum of $g(wx)p(wx)$ vanishes, while the sum at $\nu$ is
$|\operatorname{Stab}_W(\nu)|g(\nu)p(\nu)\ne0$. Expanding the product
writes these sums as the same linear combination of moments at $x$
and $\nu$. Thus `orbitMoment_fibre` identifies the common fibre with
the orbit. Taking $x=\nu$ in the nonvanishing calculation proves
`orbitMoment_nonzero`, including when the action is transitive.

## Exponential coordinates

Suppose that $x$ determines a real linear form $\ell_x:V\to\mathbb C$
and the evaluations $\ell_x(e_j)$ at finitely many vectors distinguish
points. Use the coordinates $\exp(\ell_x(v))$ for $v=0,e_j,\sqrt2\,e_j$.
If both exponentials at $e_j,\sqrt2\,e_j$ agree at two points, the
difference of the evaluations at $e_j$ is $2\pi i n$ and its $\sqrt2$
multiple is $2\pi i m$ for integers $m,n$. Irrationality gives $n=0$.
The zero vector ensures a nonempty index set even in dimension zero.

Every moment is therefore of the form
$$
 x\longmapsto\sum_{w\in W} g(wx)\exp(\ell_{wx}(v))
$$
for a sum $v$ of at most $2|W|$ of these vectors. With the positive
Fourier–Laplace exponent, multiplication by $\exp(\ell_x(v))$
corresponds to the translate $f(t-v)$.

`exists_orbit_peak` assumes all these orbit sums for arbitrary $v$
belong to a complex subspace of bounded functions closed under
multiplication and conjugation. Apply `exists_peak` to the finite
family of moments to get a real function in $[0,1]$ attaining one
exactly on $W\nu$, with complexification in this subspace. Invariance
of every element of the subspace is sufficient for invariance of the
result. The theorem leaves the choice of test space and verification
of its analytic properties to the application.
