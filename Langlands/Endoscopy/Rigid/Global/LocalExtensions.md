# The adelic class of local extensions

Let $W=(W_v)_v$ be a family of local rigid extensions, one at every place
of a number field $F$. Given lifts of places and a tower $S$,
`LocalExtensions.adelic` forms the class in the degree-two cohomology of
the adelic complex by choosing normalized continuous sections, taking
their factor sets, and applying `AdelicShapiro.adelicClass`. This is the
construction of Kaletha, *Global rigid inner forms*, §3.5, with arbitrary
local extensions as inputs.

`adelic_eq` identifies the result with the class computed from any
normalized continuous family $c_v$ of factor sets of these extensions.
The sections realizing $c_v$ must take the identity to the identity, as
one sees from $c_v(1,1)=1$. The changes of section in `LocalSection`
provide the continuous cochains needed for `adelicClass_congr`.
`adelic_congr` then gives invariance under continuous isomorphisms over
the identity on both the local bands and Galois groups. Indeed, composing
a section with such an isomorphism preserves its factor set.

For a global class $\xi$ represented by $E$, equality of its adelic image
with this class gives `LocalExtensions.localizingMap` at every $v$. It
uses the local representatives above in the construction of the
homomorphism $W_v\to E$ underlying §3.6, diagram (3.20). The input to this
construction is an equality of classes. There is no need to specify
sections or cochains, though the homomorphism can depend on choices.
