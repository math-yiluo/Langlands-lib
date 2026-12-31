# The centralizer chart and the exceptional coroot

This gives intermediate facts for the nonsquare case of Halleck-Dubé,
Lemma 16.21, pp. 159–160. To compare the stable class with the affine
Springer position, `CentralizerChart` extends the ordinary chart by
requiring its conjugating point to be the given diagonalizer after scalar
extension. Such a chart exists when the toral orbit is the given parameter.
The diagonalization supplies the torus, point and transport. Local torus
duality supplies the class map.

For an exceptional pair in a reflection-stable and Galois-stable Levi,
`action_coroot_pair` computes the Galois action on the transported coroot.
Apply the chart's dual action at the inverse automorphism and lift its
Weyl correction to a root datum automorphism. It either fixes the root or
exchanges it with its negative. Perfect duality then gives the same sign
on the transported coroot, and the nonzero root value distinguishes these
cases since two is invertible.

The positive exceptional root in the diagonalization lies in this same
pair since every other root has unit value. Thus `action_oriented` holds
for the oriented coroot as well. If the squared root value is nonsquare
in the base, `two_smul_corootClass` kills the sign ambiguity in
coinvariants. In particular the **negative** oriented coroot maps to
`corootClass i 1` by `mk_neg_oriented`.
