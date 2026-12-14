# A lattice bound for finite Hermitian annihilators

`exists_frameBox_annihilator_bound` concerns a finite dimensional simple rational algebra with involution and an invertible symmetric coefficient. For every full lattice box it gives another full lattice box containing `finiteFrameAnnihilator`, the set of all finite frequencies whose polar character is trivial on the first box.

The proof uses the following three facts.

* `splitCharacter_finite_eq_one` identifies the kernel of the finite part of the standard rational character with the integral finite adeles. Subtract the rational shift from `sub_finiteShift_mem`. The character formula `adelicCharacter_finiteToAdeles` and the integral kernel of `unitExp` force this shift to be an integer whenever the character is trivial.
* `frameTracePolar_dual_basis` identifies the coordinates in the extended polar dual basis with evaluations of the extended form on the original basis. This follows by applying `frameTracePolar_coordinates` to the dual basis and using the Kronecker delta pairing over the rationals.
* `exists_box_of_integral_coordinates` bounds the integral span of a basis of triples by adjoining all its components to a full lattice. Each integral adelic multiple of a component belongs to the completion by `closure_range_intCast_finiteAdeles`. Summing the basis expansion gives the bound.

Take the triple product of a basis obtained by extending an integral lattice basis. Its vectors extend into the given finite box. The annihilator condition on these vectors yields integral dual coordinates by the first two facts, so the third gives the asserted inclusion.
