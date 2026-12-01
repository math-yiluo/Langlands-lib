# Proof of second adjointness from the completion comparison

The natural equivariant comparison of VI.9.7 is first interpreted as an
equivalence between two actual representations of \(M(F)\): the pullback
of the fixed ambient completion along the Levi point identification, and
the completion of unnormalized opposite Jacquet. Translation by a Levi
point in either parabolic uses the same ambient group element.

Pullback along a topological group equivalence preserves the
smooth-vector submodule. Restricting the completion equivalence to that
submodule and using `smoothCompletionEquiv` yields a natural isomorphism
with unnormalized opposite Jacquet. Naturality follows from naturality
of the given completion comparison and of `smoothCompletionEquiv`.
Pullback also commutes with the half-character twist. The isomorphism
`leviOppositeJacquetNormalizationIso` then gives the normalized opposite
Jacquet functor.

The relative modular compact-induction adjunction, composed with
inflation, gives `normalizedInductionCompletionAdjunction`. Compactness
of the actual parabolic quotient and the modulus identities give its
hypotheses. Precomposing on the left with the inverse Levi point
identification gives induction from \(M(F)\). Transporting the right
adjoint along the preceding natural isomorphism proves the desired
adjunction of `leviInductionFunctor` and normalized opposite
`leviJacquetFunctor`.

Source: David Renard, *Représentations des groupes réductifs p-adiques*,
French edition dated 9 July 2026, (VI.9.6.1), printed p. 201 / PDF p. 207,
and the Hom calculation after VI.9.7, printed p. 206 / PDF p. 212.
Registered as `renard-2026-representations-groupes-reductifs-padiques`,
SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.
