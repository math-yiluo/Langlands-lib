# The trivial rigid inner twist for the prime Whittaker factor

`rigidWhittakerWeilTrivial` proves the implication
[`RigidWhittakerWeilTrivialStatement`](WeilSpecializationStatement.md). The hypothesis
`Weil.QuasiSplitChoiceExistsStatement` supplies choices on a prescribed admissible embedding.
The proof uses Kaletha, *Rigid inner forms of real and p-adic groups* (2016), §5.3, (5.1),
and §5.4, (5.10), with the [inverse datum](../TransferFactor/Whittaker.md) convention
of Kottwitz–Shelstad (2012), §5.5, (5.5.2).

`IsWhittakerNormalizedPrime` gives an inverse datum $D'$ with the same group as $D$
and with $D'.s=(D.s)^{-1}$. The lemma `IsPinnedRigidDatum.of_inverseDatum` keeps the
dual tori, pinning data and sections. The old pinned projection works for $\dot s^{-1}$
because `centerImage` and `pinnedCenter` are defined by precomposition, and $j_H$
is a homomorphism. This gives the required image $D'.s$ under the same $j_H$.
The equality of groups also transports the `dualH` field of the Weil transfer data,
leaving the Artin family unchanged.

For $D'$ the factor satisfies `IsWhittakerNormalized`. Apply
[`rigidFactorTrivial_of_isWhittakerNormalized`](WhittakerPrescribedChoiceReduction.md)
to the inverse refinement. This comparison uses the same auxiliary choices at the
initial image and at its rational stable conjugate. The scalar $\epsilon$ multiplies
both evaluations, so this argument requires no division by $\epsilon$.

Finally write the given value of (5.10) as $w=a b$ with pairing term $b$.
[`IsRigidFactorTerms.inv`](SL2PairingInverse.md) keeps the witnesses for $a$ and
replaces the transported refinement by its inverse, giving the pairing term $b^{-1}$.
Thus $w=a(b^{-1})^{-1}$ is a value of (5.1) for the inverse refinement. The comparison
just obtained gives $w=\Delta(\gamma_H,\delta_0)$.
