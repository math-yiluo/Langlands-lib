# Choosing the even orthogonal family

Apply `OrbitRepresentatives.choose` to the action `evenAdjoint` and the
inclusion of the Lie algebra into matrices. `evenNilFinite` supplies
finiteness for this determinant-one action. Set the power exponent to
$2m$ and the additional predicate to `EvenNegative`.

For a nilpotent $Y$ with $Y^{2m}\ne0$, `evenPrincipal` gives $g$ such
that $g^{-1}Yg$ satisfies this predicate. Acting by $g^{-1}$ gives the
required point. The selection lemma retains the given matrix $X$.
