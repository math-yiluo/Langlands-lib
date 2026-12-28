# The unprimed comparison on strongly regular pairs

`Langlands.Endoscopy.Rigid.rigidFactorTrivial_of_isWhittakerNormalized` proves the
inverse-pairing formula of Kaletha (2016), §5.3, equation (5.1), for a factor satisfying
`IsWhittakerNormalized`. It assumes pinned Weil data and a root Artin family
on every maximal torus of $G$, together with
[`Weil.QuasiSplitChoiceExistsStatement`](../TransferFactor/ChoiceExistenceStatement.md).
Here the normalization condition is $\Delta=\varepsilon\Delta_0$ at every strongly regular
pair with admissible choices, as in [Whittaker](../TransferFactor/Whittaker.md). It suffices to
assume this condition for a fixed scalar $\varepsilon\in\mathbb C$. No division by that
scalar is needed.

Unpack the data of (5.1). The [map onto the centralizer](StronglyRegularTerms.md)
gives strong regularity at $\delta$. The assumed existence
statement applies to the prescribed embedding on $S$ because `IsRefinedEndoscopicDatum.image`
places $D.s$ in the range of $j_H$, and the root Artin condition holds on $S$.
For $\delta_0=g\delta g^{-1}$, [IsStronglyRegularPoint.of_conj](../TransferFactor/StronglyRegularConjugate.md)
gives strong regularity at $\delta_0$, and [Weil.quasiSplitChoiceConjugate](../TransferFactor/ChoiceConjugateProof.md)
allows the same choice $c$ there using $g^{-1}$. Thus the hypothesis on $\Delta$ applies at
both points.

The two products $\Delta_0$ have identical terms except for $\Delta_{III_1}$. Its value
at $\delta$ is one. The equations defining the dual torus and $s_T$ in $c$ identify
$s_T$ with the restriction of the transported refinement along $X_*(S)\to X_*(\bar S)$,
by `IsTransportedRefinement.apply_mk_latticeMap_of_dualTorus`. The
[stable conjugacy calculation](DeltaIIIOneReduction.md) gives the inverse rigid pairing
for $\Delta_{III_1}$ at $\delta_0$. Rearranging the factors yields
$\Delta(\gamma_H,\delta)\langle\mathrm{inv}(\delta,\delta_0),\dot s_S\rangle^{-1}
=\Delta(\gamma_H,\delta_0)$. This computation concerns the unprimed factor throughout.
