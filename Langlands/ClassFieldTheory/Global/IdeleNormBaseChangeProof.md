# Proof of the idèle norm base change formula

`Langlands.ClassFieldTheory.Global.ideleNorm_baseChange` proves
`IdeleNormBaseChange`. Use the number-field adele tensor equivalences to
express the norm as a determinant norm. The pushout gives an isomorphism
between extending \(M\) to the adeles of \(K\) and extending \(P\) from \(K\)
to those same adeles. The two ways of including these tensor expressions
in the adeles of \(P\) agree on pure tensors by transitivity of the adelic
inclusions, and hence agree on the whole tensor product.

The determinant norm commutes with changing the coefficient ring from
the adeles of \(k\) to those of \(K\). It is invariant under the pushout
isomorphism over the adeles of \(K\). Applying these identities to the
underlying elements of the adele-ring units proves the equality of idèles.
