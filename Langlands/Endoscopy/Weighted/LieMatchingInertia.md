# The based inertia action of a matching torus

Work in the coordinates of `LieInertiaData` for a centralizer torus $T$
with a finite Galois extension $E/F$ and an identification of the cocharacters
over $E$ with those of $D$. `LieMatchingInertia` records two conditions on
inertia. For each $\sigma$, its inverse on the original cocharacters is the
contravariant coweight map of some ambient Weyl element. In the central
enlargement, inertia fixes the second central torus pointwise on cocharacters.

`of_commonCentre` gives a sufficient condition for the second assertion.
Suppose that the two evaluations of a central cocharacter on every $z\in E^\times$
come from a common point of the centre, the pinned central inclusion is
injective, and evaluation on $E^\times$ separates the enlarged twisted
cocharacters. Lift $\sigma$ to the separable closure and apply it to a common
point for $\sigma^{-1} z$. Its pinned image is the pinned evaluation on $z$
since the pinned action is unramified. Injectivity identifies it with the
common point for $z$. Its twisted image therefore computes the same evaluation
on $z$ before and after applying inertia to the cocharacter. Separation
proves fixedness.

## From inertia to cancellation

`weylHom` assembles the individual Weyl elements into a homomorphism by
faithfulness of the coweight map. Composition reverses the order of these
maps, exactly as inversion reverses multiplication in inertia. `twisted`
identifies the resulting action on the whole enlarged lattice by
`lieAuxiliary_weyl`. Given splitting over $E$, `fixes` transports Galois
fixedness of the geometric dual point $s$ through the tower extension and
lattice identification. Thus `based` applies `lieBasedAction` to this
homomorphism and the point `I.dualPoint s`.

When `based` is nontrivial, `obstruction` obtains an inertia element outside
the dual reflection subgroup and the action on the enlarged cocharacters.
`LieIntegralPinning.based_ramified_value_zero` uses these in
`ramified_value_zero`. Its weighted sum is evaluated with the Lie factor
at the image of the very point `W.point c` used by the orbital term. The
factor character is `lieTorusCharacter` at $s^{-1}$.

This is a consequence of the lattice criterion and compact cancellation
for the specified tori. To apply it one still needs matching coordinates
with the two inertia properties, the based action of the endoscopic datum in
these coordinates, compatible ambient and integral pinning data, the action
comparison, orbit representatives and transport of the quotient integration
data. No choice of measures is deduced from ramification.
