# Base change and comparison of split matrix charts

Extending a chart uses the tensor tower, distribution over the finite
family of matrix factors and entrywise scalar extension. The coordinate
formula on simple tensors shows that the reversed transpose still
interchanges the same factors. It also shows how an element over the
original field maps to the extended chart.

A surjective algebra map over a field from a finite product of full
matrix algebras to a full matrix algebra of the same positive size
selects a factor. Some
central factor idempotent has nonzero image because the idempotents sum
to one. Its image is a scalar idempotent in the target, hence one.
Multiplication by that idempotent gives evaluation at its index. The
remaining unital matrix map is inner by matrix Skolem–Noether, as
implemented in `UnitaryDiscriminant.exists_unit_conj_of_algHom`.
