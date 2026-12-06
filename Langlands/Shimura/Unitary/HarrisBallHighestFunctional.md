# A highest-weight functional for the ball model

In the Euclidean coordinates of the dual Levi model, apply the inverse
change of basis and pair with the highest vector of the determinant-twisted
polynomial representation dual to the fiber, the polynomial model with
exponents \(-s\) and \(-k\). The resulting linear functional
`ballLeviDualHighestFunctional` is nonzero.

Assume \(k - s \ge r + 1\). Under this bound, the section weight
`ballLeviDualSectionWeight` defines the weighted polynomial domain of the
ball model. The functional `ballHighestFunctional` is the fiber functional
composed with evaluation at the origin on this domain. It is nonzero
(`ballHighestFunctional_ne_zero`). The right-weight equation below holds on
the same domain. Without the bound the fiber action still exists, but the
polynomial sections need not be square integrable. For example, when
\(r = 1\) and \(e = s = k = 0\), a nonzero constant section has infinite
norm for the invariant disk density \((1-|z|^2)^{-2}\).

Order the negative coordinate first and the positive coordinates in their
usual order. For an upper triangular matrix in this order, the translation
term at the origin vanishes. A triangular complex Levi curve computes the
differentiated fiber action. The inverse block acts on the fiber by the
transpose of the dual polynomial model, so the dual highest vector is an
eigenvector. Precomposing `ballHighestFunctional` with the differentiated
action at such a matrix therefore multiplies it by a scalar
(`ballHighestFunctional_comp_lie`). The right weight is
\(s-\operatorname{hwWeight}_i\) in the positive coordinates and \(k\) in
the negative coordinate.
