# Reusing the choice at a rational conjugate

[`Weil.QuasiSplitChoiceConjugateStatement`](ChoiceExistenceStatement.md) starts
with an admissible choice $c$ at its strongly regular image $\gamma$ and a
rational point $\gamma_G$ with $x\gamma_G x^{-1}=\gamma$ over the separable
closure $K$. The theorem `Weil.quasiSplitChoiceConjugate` keeps $c$ unchanged,
including the original tori, embedding and point on the endoscopic torus.

First [the centralizer theorem](WeilChoiceCentralizerProof.md) for the Weil data
puts the geometric centralizer of $\gamma$ in the torus of $c$. With this
inclusion, [`IsQuasiSplitChoice.of_conj`](ChoicePointNormalization.md) applies
to $x$ in the given direction. It lifts a torus translate of the conjugator to
the simply connected cover and uses its Galois coboundary in the preimage torus.
This supplies a new witness for $\Delta_{III_1}$, the only admissibility
condition involving $\gamma_G$ in the construction of Langlands–Shelstad,
*On the definition of transfer factors* (1987), §3.4.

This proves transport starting from any such $c$. The existence hypothesis
in the rigid comparisons supplies the initial choice separately.
