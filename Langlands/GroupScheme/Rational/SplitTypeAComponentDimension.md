# Lie dimension of a split reductive group with type A components

Let \(H\) be affine and locally of finite type over a field, with a split
pinning. `SplitTypeAComponentDimensionStatement` assumes that the pinned
maximal torus has dimension at most \(r\le 8\), that the number \(t\) of
simple roots is less than \(r\), and that each component of the based
Cartan matrix has type A. It gives \(\dim\operatorname{Lie}(H)\le r^2\).

`splitTypeAComponentDimension` adds the maximal torus dimension to the
number of roots using the Lie dimension formula for the actual root datum.
`Langlands.LinearAlgebra.card_root_le_of_typeA_components` counts at most
\(t(t+1)\) roots, so the result follows from
\(r+t(t+1)\le r(t+1)\le r^2\).

This is the upper estimate for the \(E_7\) and \(E_8\) dimension contradictions
in Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994),
§6.8, Lemma 6.32, printed pp. 380–381. The statement takes the maximal torus
and simple-rank bounds for the subgroup as hypotheses.
