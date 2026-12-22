# Boundedness from bounded adjoint entries in the norm kernel: proof

`adjointEntryBoundedness` proves
`Langlands.BruhatTits.RationalPoints.AdjointEntryBoundednessStatement.{u}` at
an arbitrary universe `u`, in every characteristic. Let `F` be a
nonarchimedean local field, `G` a connected reductive group over `F`, `c`
finite coordinates on its Lie algebra, and `S` a subgroup of `G(F)` contained
in `Plancherel.rationalCommonNormKernel G` whose adjoint matrices have bounded
entries. Then `S` is algebraically bounded in `G(F)`.

## Proof

1. `adjointQuotientExistence` gives an adjoint quotient
   `hq : IsAdjointQuotient q` with `q : G ⟶ A`. The group `A` is connected
   reductive, so it and `GL_d` are affine.
2. Since `S` is closed under inverses, the bounded-entry hypothesis bounds
   the image `Ad(S)` in `GL_d(F)`
   (`MatrixRepresentation.isAlgebraicallyBounded_image_of_entries`).
3. The morphism `IsAdjointQuotient.adjointDesc hq c : A ⟶ GL_d`, through which
   `Ad` factors as `q ≫ adjointDesc = Ad`
   (`IsAdjointQuotient.comp_adjointDesc`), is finite
   (`IsAdjointQuotient.isFinite_adjointDesc`, in the module
   `Langlands.GroupScheme.Adjoint.AdjointRepresentationFinite`). The preimage
   of a bounded set under a finite morphism of affine schemes is bounded
   (`isAlgebraicallyBounded_preimage_of_finite`), so the preimage of `Ad(S)`
   in `A(F)` is bounded. It contains `q(S)` by the factorization, so `q(S)`
   is bounded.
4. `isAlgebraicallyBounded_adjoint_preimage_inter_normKernel` bounds the
   preimage of `q(S)` under `q` intersected with the norm kernel. This set
   contains `S`, because `S` lies in the norm kernel, and monotonicity of
   boundedness finishes the proof.

The proof uses no unproved statement as a premise.

## Mathematical origin

The argument is the one recorded on the page of the statement: Milne,
*Algebraic Groups* (2022 corrected reprint, source
`milne-2022-algebraic-groups`), Proposition 14.23, printed p. 285, for the
unipotence of `ker(Ad)/Z`, which yields the finiteness of step 3; and
Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023, source
`kaletha-prasad-2023-bruhat-tits-new-approach`), Lemma 2.2.10, printed p. 72,
for the reflection of boundedness by finite morphisms used in step 3. The
private lemma `bounded_of_integral` of the module
`Langlands.Endoscopy.Weighted.HyperspecialExponential.Group` runs the same
steps for subgroups with integral adjoint matrices under `[CharZero F]`, with
step 3 replaced by `isAlgebraicallyBounded_adjoint_image_of_kernel_eq_center`,
which needs `ker(Ad) = Z`; the finiteness of `adjointDesc` removes that
assumption.
