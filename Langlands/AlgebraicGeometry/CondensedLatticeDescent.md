# Descent of specified free lattices for condensed coefficients

Let `a : Λ → Λ'` be a morphism of commutative condensed coefficient rings.
Fix bases of a `Λ'`-module object on the members of a pro-étale cover. Each
basis determines a map from the free `Λ`-module on that member to the
restriction of scalars. `HasSpecifiedFreeLattice` asks for a submodule of
the restricted module on the original scheme. Its adjoint scalar-extension
map is an isomorphism, and it has local bases identifying its pulled-back
inclusion with the specified maps.

`hasSpecifiedFreeLattice_of_isDefinedOver` constructs this lattice on a
finite cover. It assumes that the adjunction unit maps on the local free
modules are monomorphisms and that the transition isomorphisms and their
inverses are defined over `Λ`. The transition condition identifies the
local cokernels on pairwise fibre products. The kernel of the map to the
product of their pushforwards, `kernelDescentMap`, then has the specified
local inclusions by the kernel descent theorem. The adjoint scalar-extension
map is an isomorphism because it is one after pullback to the cover.
