# Smooth charts for the matrix even orthogonal groups

The matrix realizations of `ArchimedeanClassicalGroups` and the reflection
of `ArchimedeanReflection` give the component descent for the full even
orthogonal group in AGIKMS (arXiv:2410.13504v3, §§1.2–1.3, §1.7 and
Appendix A.6). The dimension is $2m+2$, including $m=0$. `realCharts`
specializes the construction to both the split and the definite middle
plane over $\mathbb R$, and `complexCharts` uses the split matrix over
$\mathbb C$. The subgroup consists of all determinant-one points.

`even_section_iff` expresses the source using smoothness along the full
orthogonal group's one-parameter subgroups, the normalized covariance
law on the special orthogonal factors and the optional additional right
reflection equation. This follows from reindexing derivative directions
and restricting to the two charts. In the stable case `even_flat` checks
that an involution intertwining the zero Levi and a parameter fixed under
the adjoint action give the graph model for restriction and flat transport.

`even_weyl_cases` uses the determinant of the explicit middle reflection
and `Realized.weyl_cases` to factor a representative carrying the split
spaces. The determinant-minus-one case starts on `epsilonPair` with
pullback `evenOuter`. In inverted coordinates its representative is
$i(w)\varepsilon$. `even_negative_integral` gives the full quotient
integral at every group element when the subgroup operator realizes its
integral and preserves the chart equations. It applies the reflected
change of variables of `ArchimedeanWeylComponents` with the measure
pushed forward along `domainOuter`.
