# Descent of the centralizer action to the integral Lie cosets

`Langlands.Ngo.Counting.lieCosetAction` proves `LieCosetActionStatement`.

In a group action with base point $y$, choose a lift of each element of the Picard quotient to the stabilizer. Each lift acts by left multiplication on cosets. It preserves the test on the inverse translate because it fixes $y$. For two lifts of the same class, the inverse of the first times the second belongs to the kernel. The conjugation condition for a representative $g$ says exactly that the resulting translates of $gU$ agree. This independence gives the formula for every lift and hence the action laws.

An automorphism preserving and reflecting subgroup membership gives an equivalence on the ambient cosets by `Quotient.congr`. When it also preserves and reflects the inverse translate test, the equivalence restricts to the locus. Compatibility with the quotient action follows on representatives by the multiplication law and the intertwining identities for the stabilizer and quotient maps.

For the Lie application, projection to the original model shows that conjugating a section changes its model value by change of coefficients. The affine coordinate criterion `LieIntegralTest.mem_range_changeRing_iff` and the hypothesis on the integer ring give the test equivalence. Apply the corresponding model group result to the integral subgroup. Naturality and fixedness of the rational section give the inverse translate equivalence. Finally `coefficientStabilizerEquiv_conjugate` and `picardAut_class` give the two intertwining identities. The kernel condition follows from `picardClass_eq_one` and the assumed integrality of the conjugates.
