# Specialization of the unprimed comparison to Weil data

`Langlands.Endoscopy.Rigid.rigidFactorTrivial_of_weilChoiceExists` applies
[the prescribed-choice reduction](PrescribedChoiceReduction.md) to the Weil formulation
of the transfer data. Its conclusion is `IsRigidStableFactor` for the unprimed factor
of Kaletha (2016), §5.3, equation (5.1). The proof of Proposition 5.6 there uses the
comparison with the Langlands–Shelstad factor at the trivial twist.

The input `hex` is [Weil.QuasiSplitChoiceExistsStatement](../TransferFactor/ChoiceExistenceStatement.md).
It is an explicit assumption. In addition to the refinement, the torus family, and the
normalization with an admissible witness, the application requires
`Weil.IsQuasiSplitTransferData` and root reciprocity `Weil.IsRootArtinFamily` on every
maximal torus of $G$, for the same $q$ and `art`. The maps $j_H$ and $\ell$ used by the
refinement are the ones used by the Weil transfer data.

The `image` field of `IsRefinedEndoscopicDatum` gives a pinned projection $p$ with
$j_H(\mathrm{pinnedCenter}(p,\mathrm{centerImage}(\dot s)))=D.s$. This supplies the
range condition of `hex`. Specializing `hex` to the untwisted L-group, the trivial cocycle
and the given Artin data yields exactly the initial choices required in
`rigidFactorTrivial_of_prescribedChoices`. That theorem uses the same choice at the rational
geometric conjugate and proves the inverse-pairing formula. There is no additional transport
hypothesis and no assertion here of the existence of the initial choices.
