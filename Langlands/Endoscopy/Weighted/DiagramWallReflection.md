# The absolute lift of a barred reflection

The reflection method for the comparison motivated by Mœglin–Waldspurger
I.6.3 (13) needs the action on the full ambient torus. Here we derive the
absolute Weyl lift of a barred reflection, assuming the centralizer root
description and the coroot formulas of `DiagramFolding`.

For any orthogonal set of absolute roots, `orthogonal_product` adjoins
one reflection at a time. In the weight formula the new reflection leaves
all earlier coefficients unchanged. In the contravariant coweight formula
the earlier reflections leave the new coefficient unchanged. This gives
the sum formula in both lattices. `wallReflection` applies it to the
highest lifts. `wall_root` and `wall_coroot` specialize to one summand and
give negation by its diagonal Cartan entry.

On the image of the fixed lattice all coefficients of the coroot sum
coincide. `wall_restrict` identifies the sum with the coroot norm and
the coefficient with the highest restriction. `wall_barred` compares this
with the barred coreflection. When the direction is multipliable and the
barred root is single, the factor two lies in the barred coroot. For a
doubled barred root it lies in the root evaluation.

`weyl_unique` proves that equality of all restricted root values after
two Weyl actions at the one regular cocharacter suffices for equality of
the actions. The quotient preserves absolute positive roots, hence the
simple support of `absolute_base`. A based Weyl element is trivial.
`wall_unique` applies this criterion to any lift of the barred action at
the given chamber.
