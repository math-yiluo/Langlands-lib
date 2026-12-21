# Idèle coordinates on the norm-one Borel

Write $B$ for the upper triangular subgroup of the determinant-norm-one
group, and $Z$ for `jordanCentralizer`. The continuous homomorphism
`jordanRatio` sends a matrix to its lower diagonal entry divided by its upper
diagonal entry. The kernel consists of the elements of $Z$, since an upper
triangular matrix commutes with the standard nonidentity shear precisely
when the diagonal entries agree.

For an idèle $t$ take $s$ to be the value of `splitIdele` at
$-\log |t|/2$. The section `jordanSection` is the diagonal matrix
$a(t)=\operatorname{diag}(s,st)$. Additivity of the logarithmic norm and
the section identity `splitLog_splitIdele` give the determinant norm one
condition and multiplicativity. Direct matrix multiplication gives
$a(t)^{-1}u(x)a(t)=u(tx)$ for the shear $u(x)$, explaining the orientation
of the ratio.

`jordanBorelChart` is the resulting homeomorphism from the product of the
idèles and $Z$ to $B$, in the order $(t,z)\mapsto a(t)z$. Its inverse
extracts the ratio $t$ and multiplies on the left by $a(t)^{-1}$. These
coordinates are derived from the rank-two centralizer computation in
`KPRankTwoJordanCentralizer` and the continuous diagonal coordinates of
`AdelicGLCompactIwasawa`.
