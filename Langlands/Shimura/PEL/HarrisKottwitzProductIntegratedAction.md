# The canonical integrated action in Harris product coordinates

The positive split centre acts trivially on the canonical automorphic Hilbert space. On the
rational left quotient, right translation by a central element of this subgroup equals left
translation by the same element. Vector-valued Fubini in the split-centre decomposition
therefore rewrites the canonical integrated action as integration of the averaged test on
the norm-one group.

`harrisNormOneRightAction` and `harrisFiniteRightAction` are the actual archimedean norm-one
and finite adelic actions on this Hilbert space. The norm-one projection gives the
product action in Harris coordinates because it changes an adelic point by an element of
the positive split centre.

`canonicalIntegratedAction_eq_harrisProductIntegral` applies this comparison to an adelic
test with the specified norm-one average. Multiplication by the ratio of the product Haar
measure to the canonical quotient Haar gives the iterated integral. The inner integral
acts in the finite adelic variable with the central-character weight, and the outer integral
acts in the real norm-one variable.
