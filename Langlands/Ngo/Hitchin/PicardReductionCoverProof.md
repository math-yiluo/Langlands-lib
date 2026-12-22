# Forgetting a reduction is a finite étale cover

`picardReductionCover` proves `PicardReductionCoverStatement`, the
comparison of kernels used for Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §§4.8.2 and 4.9.1–4.9.3. Write \(e\) for the
extension homomorphism on unframed models, \(R\) for the group
representing reductions and \(r:R\to\ker e\) for the homomorphism
which forgets the trivialization.

`constant_kernel` starts with a family of points of \(\ker r\). Its
reduction has trivial underlying class, so `cover_of_trivial` supplies
sections of the underlying torsor locally on the parameter. Evaluate
the reduction at such a section. By `HasLocallyConstantSections`,
after another fppf covering this evaluation comes from a ground-field
section of the target. `exists_evaluation` realizes that section on
the trivial bundle and hence gives a ground-field point of \(\ker r\).
Compatibility of evaluation with restriction and equality of points
with equal evaluations identify the original family locally with the
pullback of this point.

The ordinary kernel is separated over the field. Thus the kernel of
\(r\) is a closed subgroup of the affine group of finite type \(R\).
`ReductionDescent.LocallyConstantPoints.finiteEtale` now makes
\(\ker r\) finite étale. The local lifts in `forget_locallySurjective`
and descent along their covering sieve make \(r\) finite, étale and
surjective. The proof assumes the models and local constancy of the
target sections. It requires no equality of dimensions as input.
