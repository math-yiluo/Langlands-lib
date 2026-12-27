# The unprimed transfer factor at the trivial rigid inner twist

`Langlands.Endoscopy.Rigid.rigidFactorWeilTrivial` proves
[`RigidFactorWeilTrivialStatement`](WeilSpecializationStatement.md).
This is the conditional comparison at the start of the proof of Proposition 5.6
in Kaletha, *Rigid inner forms of real and p-adic groups* (2016), §5.3,
pp. 601–602. It uses the unprimed convention of (5.1).

The normalizing pair is strongly regular and matching, with nonzero factor
value. The proof takes the admissible choice supplied at this pair and the
refinement `hpin.refined` of the pinned datum. These are the hypotheses needed
alongside `IsTransferFactorAt`, the torus family and the Weil and Artin data
in [`rigidFactorTrivial_of_weilChoiceExists`](WeilPrescribedChoiceReduction.md).
The same pinned dual torus map and cocharacter map occur in the refinement
and in the transfer data.

The normalizing choice need not lie on the torus of the given witness to
(5.1). The reduction uses the explicit assumption
[`Weil.QuasiSplitChoiceExistsStatement`](../TransferFactor/ChoiceExistenceStatement.md)
to obtain a choice on that torus at $\delta$. It transports this choice to
the rational geometric conjugate $\delta_0$. The change in $\Delta_{III_1}$
and the restriction of the rigid pairing to the Tate–Nakayama pairing give

$$
\Delta(\gamma,\delta_0)=\Delta(\gamma,\delta)
\langle\operatorname{inv}(\delta,\delta_0),\dot s_{\gamma,\delta}\rangle^{-1}.
$$

This is `IsRigidStableFactor`. Existence of the initial prescribed choice
remains an assumption of the theorem.
