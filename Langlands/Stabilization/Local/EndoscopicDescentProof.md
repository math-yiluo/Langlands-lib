# Proof of endoscopic descent for relevant Levis

`EndoscopicFamily.endoscopicDescent` proves `EndoscopicDescentStatement`, the
orbital quotient form of Mœglin–Waldspurger, vol. 2, VIII.3.3 (i), pp. 962–963,
through `RelevantStatement` (the theorem `relevant`) and its principal case
`PrincipalDescentStatement` (the theorem `principalDescent`).

For a surjection $f$ followed by $g$, the kernel of their composite contains
$\ker f$ and maps onto $\ker g$. The relative index formula gives the product
of kernel cardinalities. Apply this to both sides of `CentreSquare.comm`.
After taking inverses and multiplying by the ordinary coefficient, the
weight of a term is the projected weight divided by the size of the fibre.
This implements the index calculation of vol. 1, II.1.14 (4)–(6), pp. 236–237.

Now expand `theta` and apply `Coordinates.stableDescent` to each ordinary
lift. The double sum is indexed by a product. `collapse` groups it by
`Option` of a dependent pair. The `none` terms vanish. On each remaining
fibre `stable_input` identifies the value with the projected stable value
by lower stability. The kernel calculation then gives a constant summand
whose sum is the required projected term. Empty fibres contribute zero by
the coverage hypothesis. Summing over dependent pairs recovers the sum over
original Levis of `theta` on the constant terms. In the principal case
`principal_eq` reduces both sides to ordinary descent.
