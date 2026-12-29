# Direct images in the ordinary quasi-split case

Suppose the group in the ordinary context is its own quasi-split form
and the inner twist is the identity on geometric points. Then a diagram
for $(y,x)$ exists exactly when there is a direct admissible isomorphism
of regular torus charts carrying $y$ to $x$. This is
`OrdinaryContext.diagram_iff_imageAt`. Under `OrdinaryGeometry`,
`OrdinaryGeometry.image_iff` gives this description of the image relation
of the ordinary transfer factor. These results do not require the chosen
cochain of the twist to be trivial.

## Construction

A diagram has an intermediate point $z$, an admissible isomorphism
$a:T_y\to T_z$, and an inner identification $b:T_x\to T_z$.
`Diagram.inverse_inner` shows that the inverse identification is given
on geometric points by conjugation with the inverse of the image of the
chosen lift. `Diagram.direct_admissible` uses
`TransferFactor.isConjugatingIso_trans` to transport the ambient pinning
isomorphism across $b^{-1}$. Composing the original cocharacter identity
with the base change of $b^{-1}$ gives the required admissibility.
Functoriality of the Lie map and the two point identities give the point
identity for $b^{-1}a$. Thus `Diagram.direct` retains the two charts of
the original pair. Conversely `ImageAt.diagram` takes $z=x$, the
identity torus map for $b$, and the identity lift.

## Measures

The definition of `OrdinaryMeasuresCorrespond` already uses the composite
$b^{-1}a$ to identify the Cartan subalgebras. Consequently passage to a
direct image preserves the linear identification and both exponential
measure conditions. In the reverse direction the composite with the
identity is the given admissible map. This proves
`ordinaryMeasuresCorrespond_iff_imageAt`.
