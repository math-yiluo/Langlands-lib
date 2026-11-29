# Lifting through the cubic norm-one kernel after scalar extension

`exists_lift_of_transferNormOneDefectCocycle_eq_zero` lifts the scalar extension of a cocycle through a central isogeny with cubic norm-one two-torsion kernel when the transported tensor-unit defect class vanishes. The lift is on a finite Galois refinement over the new base.

The zero class supplies a tensor-unit primitive. Hilbert 90 and finite Galois refinement give a primitive with square one. Its determinant norm is a scalar one-cocycle because the defect has norm one. Dividing the primitive by this scalar norm embedded into the tensor algebra changes neither its differential nor its two-torsion property. Its norm becomes one since the norm of an embedded scalar is its cube and its square is one. The primitive is now an actual cochain of the scalar-extended kernel. The finite Galois lifting criterion gives a lift of the whole natural cocycle on that refinement.

This implements the implication from a zero central obstruction to a simply connected lift used in Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.5, printed pp. 332–334.
