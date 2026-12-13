# Local finiteness of rational diagonal translates

This gives the support bound needed to form an Eisenstein section from the rank-two tensor in the Whittaker calculation of Kazhdan and Patterson, *Metaplectic forms*, §II.3. It adapts the power Selmer argument of `KPStarSectionSelmerSupport` to a tensor with an explicit vanishing condition on the local torus.

At a given adelic point choose a lift. A coordinate box around the lift imposes the lifted level outside a finite set and places no restriction at the remaining places. Its image under the open quotient map gives a whole neighbourhood whose points admit lifts satisfying those same conditions.

Enlarge the exceptional set by the places of the tensor where level normalization or right invariance is not assumed, and by the distinguished finite places. For a nonzero translate, outside this set the local factor at the rational diagonal lift must be nonzero. Indeed right invariance removes the argument there, and the restricted product has only finitely many factors different from one. The vanishing hypothesis forces membership in the local inducing torus. By projection to the two diagonal coordinates this implies that both principal idele exponents are multiples of the cover degree.

Thus each rational entry belongs to the power Selmer group for a fixed finite set. Their ratios do too. The scalar exponent in rank two with parameter zero is one, so `finite_image_mk_torusScalarPowerSubgroup` bounds the classes modulo the scalar power subgroup. Mapping to the quotient by the rational power center gives the asserted local finiteness.
