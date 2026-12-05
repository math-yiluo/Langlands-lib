# Triangular Cayley coordinates on the upper unipotent subgroup

Let \(C\) be a geometric chart of positive size for a finite-dimensional rational algebra \(A\). Let \(S\) be a characteristic zero coefficient field with an embedding `e : S →ₐ[ℚ] PadicAlgCl p` and a scalar map `f : BaseField p →ₐ[ℚ] S` satisfying `e.comp f = baseEmbedding p`. The coordinates `upperUnipotentGradedCoordinates` compose the inverse Cayley map with the decomposition of skew tensors by superdiagonals.

Left multiplication by a fixed upper unipotent point sends the coordinate of degree \(d\) to itself plus a correction depending only on degrees strictly less than \(d\). In the tensor product congruence, the contribution from the fixed left factor cancels. The inverse Cayley congruence carries the remaining linear term to the difference of the original skew inputs.

For regular diagonal \(t\), the map \(u\mapsto t^{-1}u^{-1}tu\) acts in degree \(d\) by the linear equivalence `upperSkewDegreeDisplacementEquiv` plus a correction from degrees strictly less than \(d\). The position masks commute with the linear displacement, since both act entrywise. The graded Cayley displacement congruence therefore shows that applying the inverse of the degree-\(d\) linear equivalence and subtracting the original coordinate gives a function of earlier coordinates.
