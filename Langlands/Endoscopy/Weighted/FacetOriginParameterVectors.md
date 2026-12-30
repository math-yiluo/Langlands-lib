# Integral vectors at the tame level

On the subgroup of `exists_level`, Galois acts on chart coordinates by
acting on each coefficient. `Fixed.smul_expand` proves this separately
for the toral summand, where the weight action is trivial, and the root
summand, where every chosen root vector is fixed. The action therefore
commutes with the shift's adjoint action, since every diagonal factor
on a root line is fixed. It also commutes with the inverse action. The
translator is fixed, so the adjoint action of `move` commutes with
Galois transport as expressed in `Fixed.ad_move`.

For `test_fixed`, choose a basis of the integral weight lattice. The
dual functions, composed with the integer map to the separable closure,
give integral toral vectors fixed by the subgroup. The chart root
vectors are integral and fixed as well. Expanding an integral vector in
these generators gives coefficients equal to its toral values on the
basis and its root coordinates, all integral. Hence a linear functional
reducing to zero on every integral fixed vector reduces to zero on the
whole integral lattice, by additivity and multiplication by integral
scalars. This supplies the linear step for testing adjoint derivatives.
