# Proof of quadratic descent for SL₂

`quadraticDescent` proves [QuadraticDescentStatement](KostantAOne.md).
Let $F$ be a nonarchimedean local field with $2\ne0$, write $K=F^{\rm sep}$,
and let $d$ be the chosen uniformizer. In particular $2$ is nonzero in
$K$, so `IsSepClosed.exists_pow_nat_eq` gives $x\in K$ with $x^2=d$.

## The regular parameter

`orbit_iff` identifies the Weyl quotient by the square of the weight-one
coordinate. The inverse of any lattice automorphism sends $1$ to a unit of
$\mathbf Z$, hence to $1$ or $-1$. Conversely the identity and the reflection
of the positive root in `Nonstandard.AOne.based` realize these two signs.
Equality at $1$ determines a linear map out of $\mathbf Z$.

The vector $i\mapsto ix$ has nonzero root values $\pm2x$. Since the pinned
action is trivial, each Galois automorphism preserves the square criterion
for every representative. For integrality, the normalized extension
valuation gives $v(x)+v(x)=1$. The elements of nonnegative valuation form
an additive subgroup, so they contain every integral multiple of $x$.

The order of a square in $F$ is even or infinite, whereas $d$ has order
one. If every automorphism fixed $x$, the fixed-field theorem for the
Galois extension $K/F$ would give a square root in $F$. An automorphism
moving $x$ necessarily sends $x$ to $-x$, and it also moves $-x$. This
proves the simultaneous sign change in `QuadraticOrbit`.

## The rational tangent

For a geometric lift with coordinate $x$, put
$$
 H_x=\begin{pmatrix}x&0\\0&-x\end{pmatrix},\qquad
 Y_d=\begin{pmatrix}0&d\\1&0\end{pmatrix},\qquad
 C_x=\begin{pmatrix}1&-x\\0&1\end{pmatrix}
     \begin{pmatrix}1&0\\(2x)^{-1}&1\end{pmatrix}.
$$
Changing $x$ to $-x$ changes the Cartan vector $H_x$ while preserving
$Y_d$, since $d=x^2$.

The lemma `slice_iff` evaluates the
$(1,1)$ and $(1,2)$ entries of the commutation equation with $E_{12}$
using one-based matrix indices. They force the lower-left entry of $Z$
to equal one and its diagonal entries to agree. Trace zero then forces
both diagonal entries to vanish. Determinant $-x^2$ gives the upper-right
entry $x^2$. The converse follows entrywise.

`exists_realization` uses `SpecialLinear.exists_lieMatrix_eq` on the
trace-zero companion matrix $Y_d$ over $F$ and the diagonal matrix $H_x$
over $K$. Naturality of the defining representation identifies the matrix
of the extended rational tangent with $Y_{x^2}$. Both elementary factors
of $C_x$ have determinant one. Entrywise multiplication and cancellation
of the nonzero denominator $2x$ give
$$
 C_x H_x=Y_{x^2} C_x,\qquad
 \sigma(C_x)=C_x\begin{pmatrix}0&2x\\-(2x)^{-1}&0\end{pmatrix}
 \quad\text{when }\sigma x=-x.
$$
The affine point equivalence realizes $C_x$ in $\mathrm{SL}_2(K)$.
`MatrixRepresentation.tangentMatrix_conjugation` and injectivity of
`SpecialLinear.lieMatrix` turn the intertwining formula into the required
adjoint equality. The second formula is precisely the matrix product
`lift x * correction x`.

This calculation uses the explicit split matrix slice and yields the
rational vector and geometric conjugators in the tangent kernel model.
It makes no comparison with a separately supplied pinning or Haar measure.
