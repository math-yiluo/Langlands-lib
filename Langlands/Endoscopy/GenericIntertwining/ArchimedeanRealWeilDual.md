# Inverse transpose on real Weil parameters

The GL changes in AGIKMS §1.7 include taking a dual. For the real GL
factor, `ArchimedeanRealGLTranspose` identifies the Hilbert parameter of
the pullback by inverse transpose. Its `realPositiveDual` replaces a
character by its inverse and the inducing character $\chi$ of a plane
by $z\mapsto\chi(\bar z)^{-1}$ to retain the positive weight convention.
Here we derive the corresponding matrix formula on the real Weil group.

## Pairing of planes

For $x$ in the new plane and $y$ in the original plane, put
$\epsilon=\chi(-1)$. The linear equivalence `realPlaneDuality` into
the dual is given by
$$B(x,y)=y_1\epsilon x_2+y_2x_1.$$
It is the exchange of the two coordinates followed by multiplication
of the first by a unit and the identification with the linear dual.
The two diagonal character values cancel against their inverses in
the two terms of the pairing. On the other component the original
action sends $y$ to $(\chi(z)y_2,\chi(\bar z)\epsilon y_1)$.
The new action sends $x$ to
$(\chi(\bar z)^{-1}x_2,\chi(z)^{-1}\epsilon^{-1}x_1)$.
Substitution exchanges the two terms and preserves the sum. On a
character line the invariant pairing is ordinary multiplication.

## Coordinates and arbitrary presentations

`realModel_duality` adds these pairings by the equivalence between
the product of duals and the dual of a product. For an original
coordinate map $e$, `realWeilMatrix_duality` chooses the new coordinates
$f$ by requiring $f(x)\cdot e(y)=B(x,y)$ with the bilinear dot product.
Invariance moves the action of $g$ on the first variable to $g^{-1}$
on the second, so the new matrix is $\phi(g)^{-t}$.

For an irreducible unitary Hilbert representation with matrix parameter
$\phi$, `IsRealMatrixParameter.transpose` combines the Hilbert comparison
and boundedness of the positive dual to obtain a matrix parameter for
the pullback. `realWeilMatrix_perm` then gives, for any choice of this
parameter, a single $a$ such that its matrices are
$a\phi(g)^{-t}a^{-1}$ on both components.
