# Components for the group of units on a spectral fibre

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§4.4.1–4.4.3
(pp. 59–60) and §5.1 (pp. 90–91), relates the symmetries of the linear
Hitchin fibre to line bundles on the spectral curve and their degrees on
the normalization. The comparison here uses a smooth affine commutative
scheme $J$ representing the units of the universal incidence cover. An
identification of this $J$ with a matrix centralizer is a separate step.

For a parameter $a$ over $S$, let $Y\to X_S$ be the spectral cover of
degree $n+1$. For a field-valued point $s$ of $S$, `Spectral.fiberMap` is
the induced map $Y_s\to (X_S)_s$. The cartesian square `fiberSquare`
preserves finiteness, flatness, local finite presentation and rank. Pulling
back the group along $a$ and then to the fibre gives `fiberGroup`, which
represents the units of this induced cover by `fiberUnits`.

Assume `UnitTorsorStatement` and a frame equivalence $L$. Then
`Spectral.fiberComponents` identifies the components of torsors for
`fiberGroup` with the line components on $Y_s$. For a torsor restricted
from the family, `fiberComponents_pull` computes this component by
pulling back the line class from $Y$ using the base change comparison for
torsors. When the parameter itself is field-valued,
`Spectral.parameterComponents` applies directly to `centralizer X J c`
and `curve X c` over the parameter field.

For a general finite flat cover locally of finite presentation with this
unit and torsor data, `UnitTorsorEquivalence.gmComponents` composes the
additive equivalence to line components with the inverse frame comparison
on components. On a representative it recovers the class of the inverse
image under the restriction equivalence. Thus `multidegree` transports
`SpectralPicardFormula L Z d` from multiplicative torsors on the covering
scheme $Z$ to torsors for the group of units on the base. The proof uses
the same normalization, lifting of line bundles and framed kernel of
dimension $d$ as in the hypothesis. `Spectral.fiberMultidegree` applies
this argument to $Z=Y_s$. The resulting coordinates are the degrees of
the recovered line on the connected components of the normalization.
