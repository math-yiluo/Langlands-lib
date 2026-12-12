# Frobenius-fixed diagonal similitude groups

At a completed coefficient coordinate write the split diagonal torus as the diagonal units \(a_i\) and a multiplier \(c\). The two evaluations of the \(i\)-th diagonal entry are \(a_i\) and \(c/a_{i^{\mathrm{rev}}}\). If Frobenius exchanges the two quadratic evaluations, its action on the first evaluations therefore sends \(a_i\) to \(\sigma(c/a_{i^{\mathrm{rev}}})\).

`QuadraticEvaluationFamily.fixed_evalTorus` proves that the paired evaluations and the multiplier intertwine all powers of this action with the corresponding Frobenius powers. The proof applies the scalar and paired fixed-image criteria to a coordinate tuple and its inverse, then reconstructs a torus element with `evalTorus_mem_range`.

`CompletedQuadraticCoefficientChart.fixed_cyclicBaseTorus` identifies the fixed points of the arithmetic cyclic shift with the image of the base torus. The shift forces the coordinates to be constant and Frobenius at the wrap fixes their common value. `fixed_cyclicUpperTorus` identifies the fixed points of the degree power of the shift with the upper torus image. Each full turn applies the same paired Frobenius to every coordinate. The number of turns is the unramified field degree of an upper factor.

These are diagonal coordinate calculations for the Levi fixed-point presentation used in the elementary-function comparison. They implement the completed Frobenius and its powers concretely in terms of the quadratic evaluations. The comparison setting is Labesse, “Fonctions élémentaires et lemme fondamental pour le changement de base stable,” Duke Mathematical Journal 61 (1990), pp. 519–530, pp. 520–522.
