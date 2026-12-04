# The real Lie model as a real form of the complexified Lie algebra

The norm-one group has the real Lie model `HarrisUnitaryLieModel n I d` of tuples \(Y\) with
\(\sigma Y=-Y\), where \(\sigma\) is the signature adjoint `harrisArchimedeanInvolution`. At
the distinguished index \(\sigma X=JX^*J\) with \(J\) of signature \((n-1,1)\)
(`harrisArchimedeanInvolution_apply_self`). `harrisUnitaryLieRealForm` makes this model a
`ComplexRealForm` of the complex Lie algebra `HarrisUnitaryLieAlgebra n I`. The inclusion
`harrisUnitaryLieModelInclusion` is \(Y\mapsto Y\). The real part
`harrisUnitaryLieRealPart` is \(X\mapsto(X-\sigma X)/2\), and the imaginary part is the real
part of \(-iX\) (`negIMul`). The identities of a real form follow because \(\sigma\) is
conjugate-linear and involutive.

The compact Lie algebra `harrisUnitaryCompactLie` consists of the tuples whose distinguished
component commutes with \(J\) (`mem_harrisUnitaryCompactLie_iff`). Since \(\sigma\) preserves
this commutation, the real and imaginary parts of its elements again commute with \(J\)
(`harrisUnitaryLieRealForm_re_commute`, `harrisUnitaryLieRealForm_im_commute`).

The signature adjoint of a point of the norm-one group is its inverse
(`harrisArchimedeanInvolution_harrisUnitaryMatrix`), so conjugation \(Y\mapsto gYg^{-1}\)
preserves the model (`harrisUnitaryMatrix_conj_mem`). `harrisUnitaryLieModelAd` is this action
by real-linear maps. The inclusion intertwines it with the Library's adjoint representation
`HarrisUnitaryGroup.adjoint` (`harrisUnitaryLieModelInclusion_ad`).

The Lie algebra of the real group and its complexification follow the conventions of
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of Reductive
Groups*, second edition, 0.1.5, printed p. 2.
