# Ellipticity and the matrix center index

`MatrixEllipticLaws` gives a criterion for the two branches of the local endoscopic coefficient of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.12, p. 229. It is a matrix formulation useful for comparing those coefficients as in III.3.6, pp. 353–354.

Suppose the ambient dual group is algebraic in the chosen complex matrix realization. For any endoscopic datum $D$, its fixed dual center `Coefficient.fixedH D` is then algebraic, and `D.IsElliptic` holds exactly when `matrixCenterIndex D` is nonzero. Here the index is taken in the fixed endoscopic center relative to its intersection with the full ambient dual center. The relative index in Lean is zero for infinite index.

The criterion comes from the finite component group of an algebraic matrix group. Containment of the identity component in the ambient center gives finite index. Conversely a closed subgroup of finite index is open and contains the identity component. Thus for any natural numerator $m$ the coefficient equals $m$ divided by this index in $\mathbb C$, including the nonelliptic case by Lean's convention for division by zero. This last formula is a consequence of the piecewise definition in `EndoscopicIndex`.
