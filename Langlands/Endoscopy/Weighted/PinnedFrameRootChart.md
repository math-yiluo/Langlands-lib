# The geometric chart on a matching frame

The diagram comparison of Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §5.3, p. 151, uses the isogenies between the tori.
For the explicit factors of Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.2.2, pp. 32–33, one needs
the Galois action on the lattice used for restriction to the fixed torus.

Take an `OrbitMatch` on a pinned frame over a characteristic zero
nonarchimedean local field. `fixedCoords` uses the isomorphism
`barredIso` from `DiagramFrameLattice`. It identifies the barred
cocharacter lattice with the geometric cocharacters of the frame's
connected fixed torus \(W\). `frameAction` transports the ordinary
Galois action on \(W\) across this integral identification.

The quotient characters transported by the frame are exactly the
reference characters by `ref_character`. In `fixed_pair` the frame
comparison square identifies their pairing on the projection of
the fixed lattice with the pairing after the rational composite
\(W\to S\to U\). This composite commutes with Galois on cocharacters.
The Galois pairing identity then proves `dual` with the inverse action
on the cocharacter argument.

If the twist preserves the simple system, `rootChart` combines these
data with existence of norm characters and `DiagramAmbient.double_period`.
Its character coordinates are those of the frame torus itself. The
chart is over the separable closure and requires no unramified splitting
assumption on the moving torus.
