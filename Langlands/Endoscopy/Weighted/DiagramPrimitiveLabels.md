# Lattice labels above an indivisible restriction

This calculation gives the ambient multiplicity in the normalizer
products for Mœglin–Waldspurger I.6.3(13). Let the diagram twist
preserve the base. For an indivisible restriction $r$, `lifts` consists
of the roots over $r$ and `doubles` of the roots over $2r$. The
proposition `multiple` says that the latter set is nonempty.

By the characterization of `primitiveRestriction` the two sets cover
its fibre at $r$. They are disjoint since the restriction is nonzero.
When $2r$ occurs, `double_labels` applies the partition of
`DiagramDoubleFibre` to show that the two sets have the same root sum
and the same coroot sum. Hence the sum over the whole fibre is once
or twice the sum over `lifts`, according to `WeilInversion.ambient`.

`primitive_roots` and `primitive_coroots` give the result inside the
root and coroot lattices. This allows evaluation by homomorphisms
defined only on these lattices. `primitive_root_product` and
`primitive_coroot_product` transport the sums to products by such
homomorphisms, with the same exponent in the two formulas.
