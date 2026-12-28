# The shift dimension on regular signed fibers

`Langlands.Endoscopy.Generic.SignedRegularRankStatement` concerns a
characteristic zero nonarchimedean local field $F$ and a finite normed
extension $E$ with involutive $F$-automorphism $\sigma$ (possibly the
identity). Both fields are complete and ultrametric. Let $i$ identify a
finite-dimensional normed $F$-space $T$ linearly with the skew subspace
of the signed adjoint on $M_{n+1}(E)$. Write $d_x$ for the commutator
with $i(x)$ in these coordinates and let $i(z)$ be the opposite unit
shift. Put $r=\dim_F\ker d_z$.

* If the characteristic polynomial of $i(x)$ is separable over $E$,
  then $\dim_F\ker d_x=r$.
* Let $\theta$ be the signed twist. There is an open neighborhood $U$
  of zero in $T$ such that whenever $t\in F^\times$, $t^2x\in U$ and
  $g=p^{-1}y\theta(p)$ is fixed by $\theta$ with matrix
  $\exp(i(t^2x))$, the characteristic polynomial of $y\theta(y)$ is
  separable over $E$ exactly when that of $i(x)$ is. The fixed space of
  `signedTangentAction` at $y$ has dimension $\dim_F\ker d_x$, hence
  dimension $r$ under this separability condition.

The first assertion comes from the weighted power bases of
`SignedPowersStatement` and `SignedCyclicStatement`. The second combines
`UnitExponentialAlgebraStatement` with the fixed-space calculation in
`SignedAdjointDiscriminantStatement`. This supplies the common dimension
on the classes meeting a sufficiently small signed chart. Separability
here concerns the characteristic polynomial, a stronger condition than
separability of the minimal polynomial alone.
