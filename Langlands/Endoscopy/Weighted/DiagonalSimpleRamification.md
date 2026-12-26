# Ramification at a simple endoscopic zero

For an ideal $p$, `SimpleZeroAt p a` means $a\in p$ and $a\notin p^2$.
Let $q$ be a maximal ideal of the normalization of the first cover chart
in the finite toral lift, and let $p$ denote its contraction. At a simple
zero of the endoscopic discriminant at $p$, `even_ramification_of_simple`
proves that the ramification index at $q$ over this chart is even.
`inertia_ne_bot_of_simple` then rules out trivial inertia over the cover
field, since the index is the order of inertia.

The key observation concerns any extension of Dedekind domains with
torsion-free upper ring over the lower one. A simple zero $a$ has
multiplicity one in the sense that $p$ occurs once in $(a)$. By the
multiplicity formula for extension of ideals, $q$ occurs in the extended
ideal with multiplicity $e(q/p)$. If the extended ideal is a square, this
multiplicity is even. In Lean the formula uses extended natural numbers,
and applying `ENat.toNat` gives divisibility by two in the naturals.

In the normalization the endoscopic discriminant is the product of
integral root values. The involution sending a root to its negative has
no fixed point on the root indices, as one sees from the self-pairing.
Its paired factors generate the same principal ideal, even in residue
characteristic two. Removing one pair at a time proves that the ideal of
the full product is a square. The normalization is Dedekind by separability
of the finite lift and torsion-free by the inclusion of the chart into the
lift field. This gives the hypotheses for the multiplicity argument.
