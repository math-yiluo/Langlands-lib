# Lifting a split torus through a smooth homomorphism with unipotent kernel

`SmoothUnipotentTorusLiftStatement` applies to a smooth homomorphism
\(H \to Q\) of affine groups over an algebraically closed field, with
\(H\) locally of finite type and with unipotent kernel. Each closed split
torus in \(Q\) lifts isomorphically to a closed split torus in \(H\).

Pull back the homomorphism along the given split torus and take the
identity component of the pullback. This component maps smoothly and
surjectively to the torus. Its kernel is a closed subgroup of the original
unipotent kernel. The rational point groups of the kernel and torus are
solvable, which gives solvability of the connected pullback. The rational
point factorization by a maximal torus and a unipotent subgroup makes
the map from the maximal torus surjective on points. The torus map is a
closed immersion because the kernel is unipotent, so it is an
isomorphism.

The factorization of the connected solvable pullback is
`solvableUnipotentFactorization`. This is Milne, *Algebraic Groups*
(2017), Theorem 16.33(d), printed p. 336: over an algebraically closed
field a smooth connected solvable group is the semidirect product of its
unipotent part and a maximal torus. In the comparison of split ranks of
fixed groups, the lift is the step over the algebraically closed residue
field. It plays the role of the torus lifting through a unipotent normal
subgroup in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Lemma 12.2.5, printed p. 442, without a stability requirement.
