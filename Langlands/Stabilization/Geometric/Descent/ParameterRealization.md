# Realized parameters above an elliptic section

Arthur, *A stable trace formula II. Global descent formulas*, §3, Proposition 3.1(i)–(ii), pp. 35–40, compares the ambient and descendant data on the same torus. Here the section has an `EllipticPresentation` and the represented centralizer is connected reductive. The ambient connected reductive group has a specified dual model. The Weyl data for the inclusion of the descendant centre are inputs.

`Realizes.lift` shows that any lift inducing the prescribed torus action lies in the subgroup of the datum. The difference from a lift in the subgroup lies in the dual group and centralizes the full torus, so it is in the torus by the dual embedding property. `Realizes.group_eq` then compares two realizations of the same point. They have the same kernel by the connected centralizer formula. Over each Galois element they contain a common lift, so their cosets agree.

`ambient_iff_realizes` combines the matrix extension criterion with functoriality of the maps on the two centres. A `Realization` retains the actual Galois datum at a torus point above the prescribed descendant parameter. Forgetting the datum is surjective by that criterion. Consequently `realization_nonempty` characterizes existence by membership of the descendant class in the image of the ambient localization kernel.

`parameter` maps onto the fibre of the cochain calculation. Two realizations have equal images exactly when their torus points are carried to each other by a representative of a fixed Weyl coset up to an ambient central point. This is the equivalence criterion in the indicated torus coordinates. The result does not identify these data with pairs including the rational semisimple class or compute geometric outer automorphism groups.
