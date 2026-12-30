# Localization kernels on the global transfer lists

The coefficient comparison of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VI.6.1–2, pp. 705–706, uses the
invariance of two localization kernels under Levi descent. We apply the
character-module result `Descent.centreLocalization` of VI.6.1 directly
to the ordinary global data of `UnipotentPositionWeights`. This allows
the two transfer lists to use different Weil groups. The only common
acting group required here is the absolute Galois group of the number
field. No stabilization theorem is used in the argument.

## Character modules and principal terms

`CentreCharacters` records a finitely generated integral module with
Galois action of open kernel. Its `order` is the cardinality of the kernel
of localization in degree one on the dual complex points. It is positive
by `Coefficient.kerOneFacts` and the zero class. A `LeviCentreRestriction`
is an equivariant surjection from the Levi character module to the
ambient one with a finite basis of the kernel permuted by Galois. It
induces an additive equivalence on localization kernels. Taking
cardinalities gives `order_eq`, and applying it to both centres gives
`ratio_eq` for the endoscopic order divided by the original order.

For a proper list entry `GlobalWeights.centres` uses the two centre models
of its global datum. For a principal entry it uses the same supplied
module twice, so the quotient is one by positivity. Hence `kernel_eq`
computes the kernel factor in either case. `kernel_descent` requires the
two character restrictions for these lists, with a choice of common
module at each principal entry. It derives equality of the factors even
when a principal Levi term occurs under a proper ambient datum.

## Other orders

`outerAt` gives the underlying type of the outer group at a proper entry
and a singleton at a principal entry. Given an identification of the fixed
centres preserving the ambient subgroup as in `GlobalExtensionOrbits`, a
bijection of outer groups as sets, and the value of the kernel ratio,
`orders_eq` computes the entire triple of transfer orders. The geometric
existence of the character restrictions and of these identifications is
an input.
