# Stalks of the sheaves of sections on finite torsors

A site point together with a lift to an object determines a point of the
slice site. Its pointed objects are the pointed neighborhoods of the
original point equipped with a map to the chosen lift. The forgetful
functor from this slice of the cofiltered category of neighborhoods is
initial. The colimit formula for stalks then gives `restrictedStalkIso`,
which identifies the germ from a slice neighborhood with its original germ.

For a torsor whose sections split along the translated graphs, restriction
to the slice site exhibits the sheaf of sections over the product with the
cover as a product of copies of the restricted coefficient sheaf. The
projections take sections along the graphs labelled by the deck group.
For a finite deck group, taking the stalk preserves this product because
filtered colimits of modules are exact. After the restriction isomorphism,
`stalkGraphFanIsLimit` gives the resulting product of stalks at the base
point. The projection formula applies on every pointed neighborhood with
a map to the chosen lift.
