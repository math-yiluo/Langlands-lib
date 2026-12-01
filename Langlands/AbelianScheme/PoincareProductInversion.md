# The Poincaré bundle on the product under the two inversions

Let \(A\) be an abelian scheme over \(S\) with a chosen dual scheme and the
data from which `dualAbelianSchemeFromEvaluation` builds the dual abelian
scheme \(A^\vee\), together with the named Picard premises used there.

`poincareOnProduct` is the line bundle \(\mathcal P\) on the fibre product
\(A\times_S A^\vee\) (the underlying object `A.X ⊗ (A^∨).X` of the product
abelian scheme `AbelianScheme.prod`) obtained by pulling back the Poincaré
family `poincareFamily` along the pair (second projection, first projection)
into the total space of the family. Its isomorphism class is the Poincaré point
class at the two projections (`isoClass_poincareOnProduct`).

`dualFactorInversion` \(\sigma_{A^\vee}=(1,\iota)\) and `firstFactorInversion`
\(\sigma_A=(\iota,1)\) invert one factor of the product. They are involutions
and commute (`dualFactorInversion_involutive`,
`firstFactorInversion_involutive`, `firstFactorInversion_comm`); the generic
statements for two group objects of a cartesian monoidal category are
`lift_comp_lift_inv_snd`, `lift_comp_lift_inv_fst` and
`lift_inv_fst_comm_lift_inv_snd`.

The main statements are that pulling \(\mathcal P\) back by either inversion
gives an inverse of \(\mathcal P\):
\[
\sigma_{A^\vee}^*\mathcal P\otimes\mathcal P\cong\mathcal O,\qquad
\sigma_A^*\mathcal P\otimes\mathcal P\cong\mathcal O
\]
(`nonempty_dualFactorInversion_tensor_iso`,
`nonempty_firstFactorInversion_tensor_iso`). The class of the pullback is the
Poincaré point class at the composites with the projections
(`familyPointClass_comp`), that is at the inverse of one projection in the group
of points. The classes are multiplicative in the dual variable
(`familyPointClass_poincareFamily_mul_left`) and, by the theorem of the square,
in the variable on \(A\) (`familyPointClass_poincareFamily_mul_right`, which
uses the premise `PicardZeroPullbackStatement`). Multiplicativity at the unit
point shows that the class at the unit point is trivial, so the product of the
two classes is the class at \(u^{-1}u=1\), which is trivial; equality of classes
gives the isomorphism (`LineBundle.isoClass_eq_iff`).
