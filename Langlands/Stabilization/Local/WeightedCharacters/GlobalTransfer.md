# Transfer of the global weighted character

`GlobalTransferStatement` gives the relevant case of the first proposition
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.4.9, pp. 1202–1203. With the same measures on the imaginary
quotients in (1) and (2), the conclusion for every orbital class $f_V$ is
$$
 I^{\tilde G,\mathcal E}_{M'}(\pi'_V\otimes c'{}^V,f_V)
 = I^{\tilde G}_{\tilde M}(\pi_V\otimes c^V,f_V).
$$
The statement makes explicit the inputs required to apply X.4.1 and X.4.8
to the rows and scalar factors of `GlobalExpansion`.

## Transfer outside the finite set of places

`C` supplies the quasi-automorphic family $c'{}^V$.
`ParameterImage.inclusion` identifies the bottom datum with that of a
relevant spherical transfer in the same system. For every Frobenius, a
single element of the endoscopic extension has the prescribed image on
each side. `ParameterImage.target` uses the transfer clause of
`QuasiAutomorphic` to give the image $c^V$ with its quasi-automorphy.
`trivial` permits the unchanged parameter in the identity case.

The two decompositions use the same `WeightTree`. `GlobalWeights.Matches`
requires the X.4.1 comparison for the **individual blocks**, including
the lower Levis used in the recursion, almost everywhere on each quotient.
This includes the identification of the adjoint weight spaces, Euler
factors and symmetric derivatives for the two parameters. These input
identities can use `MaximalWeightStatement` for a single line. The
comparison for the whole decomposition follows by `UnramifiedDescentStatement`
under `S.Compatible`. `LowerCoordinates` records the two fixed-centre
realizations, the inclusion of endoscopic extensions and the identification
of the relative index with the one in `sumTranslates`. The conversion from
the barred-centre coefficient uses `LeviCoefficientStatement`.

## Transfer at the finite set of places

For almost every twist and each intermediate datum, `UpperTransfer` gives
the comparison families of X.4.8 on a common regular locus accumulating
at zero, one family per summand of the finite tensor decomposition.
It records the unitary central characters, the reindexing of the upper
translates and their coefficients. Its `stable` field identifies the
limit **at each translate** with the stable row in (5), evaluated on the
transfer of the test. Its `ordinary` field identifies the weak limit on
the ordinary side with `InducedRow.invariant` for the induced transfer.
These are the realization and continuity hypotheses on the spectral
input. The equality between the two sides of (5) after summing is a
consequence of `SemiGlobalTransferStatement`. No unitarity of the
transferred representation is required.

The input `D.Converges` concerns the stable integrals. The result compares
the finite sums of integrals and uses the common stable weight in each
upper fibre. It does not construct the inducing representations, the
continuations, or the incidence data of the endoscopic Levis.
