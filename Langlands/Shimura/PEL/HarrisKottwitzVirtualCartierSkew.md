# The Cartier transpose of a polarized Weil pairing

For a finite $p$-group scheme $T$, `Alternating` says that the pairing
associated to $a:T\to T^D$ evaluates to one on the diagonal over every
test scheme. `Alternating.flip` expands the diagonal on a product of two
points to obtain inversion upon exchanging the arguments.
`Alternating.skew` then applies extensionality of dual points, naturality
of evaluation and the defining equation of a bidual evaluation map to
identify the transpose with $-a$.

`weilCartierMap` restricts a morphism to the dual abelian scheme to the
$p^n$-torsion and composes it with the Weil identification of that torsion
with the Cartier dual. For a polarization, `weilCartierMap_alternating`
evaluates the identification via `weilLevelIso_character`. The two
presentations of the torsion restriction agree after the monic inclusion,
so the result follows from `relativeFiniteWeilAlternation` and the inclusion
of the roots of unity into the multiplicative group.

For a finite source with `CoherentDual`, `integral_alternation` applies
`towerPairing_alternating` to these skew morphisms, expressing a functional
by surjectivity of the specified duality. Functoriality identifies pullback
by the composite with the lifted functional followed by pullback by the
polarization. Finally `alternatingFrame_of_coherent` clears a positive
denominator of a rational polarization using `alternatingFrame_of_integral`.
