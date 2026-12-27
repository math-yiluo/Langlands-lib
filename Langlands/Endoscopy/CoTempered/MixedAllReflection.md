# Good reflection covariance for mixed induction

`AllReflectionStatement` supplies the reflection hypothesis of
`MixedAllDeterminant.AllDeterminantStatement` in the mixed comparison of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7.6(c). It is a derived statement
for one presentation in the full even orthogonal case. Its geometric inputs
are the reflection chart and the sign conditions used in
`Tempered.InducedLabels.OrderedGeneratorData`.

`Sign` asks for a character of the ambient group with values one on the
identity component and minus one elsewhere. On the parabolic it must read
the component of the residual projection. For each good reflection,
`ReflectionIntegral` requires one Weyl kernel realizing the unpaired
normalized operators for all inducing classes, with the indicated unipotent
subgroup in the kernel of the character.

Assume a residual determinant twist with an action on occurrences, invariance
of dimension under conjugate duality, residual `ECR2` and constancy of the
residual labels on fibers. Assume also `SignedData`, `ReflectionChart` and
`Sign`. Then for each pair of determinant partners there is an equivalence
from the twisted induction to its partner, with the same ambient character
for all pairs. The equivalence intertwines the paired operators at every
good reflection up to the parity character of the associated component
generator's determinant.

The signed Levi trace identity controls the extensions at residual component
zero. The Weyl integral transports the residual equivalence on the induced
spaces, and the reflection chart computes the scalar. These comparisons do
not require temperedness or multiplicity one for the mixed packet.
