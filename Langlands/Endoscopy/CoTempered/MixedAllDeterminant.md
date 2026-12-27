# Determinant support for mixed induction

`AllDeterminantStatement` is an internal reduction for the mixed comparison
in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §7.6(c). For a presentation `p` of
`x`, assume the catalog dimension is invariant under conjugate duality, the
local intertwining relation `ALIR` at `x`, normalization and multiplicativity
of the paired operators as in `Normalized`, and the identity Weyl extension
formula `ResidualScalars` on each residual occurrence.

In the full even orthogonal case, require a determinant twist on residual
classes with an action on the residual packet and the property `Reflection`.
This property uses one character of the ambient group, equal to one on the
identity component and minus one elsewhere. For each pair of inducing classes
related by the residual twist there must be an equivalence from the twisted
induction to the partner induction. It must intertwine every good reflection
up to the parity character evaluated on the determinant of the corresponding
component generator.

Then for each component representative `s` at `x` the packet distribution at
`s` vanishes on tests supported on the component opposite to its determinant.
The reduction allows repeated inducing labels. It uses the residual action to
pair the terms indexed by occurrences and the scalar extensions to account
for all the residual generators. It leaves the equivalences and the good
reflection computation as explicit inputs.
