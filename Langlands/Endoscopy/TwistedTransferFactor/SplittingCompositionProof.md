# Proof of composition of twisted splitting paths

`splittingComposition` proves [SplittingCompositionStatement](SplittingComposition.md). The Weyl calculation uses the entire character lattice. If $\chi$ is a character of $T_K$, `Splitting.character_transport` and the Weyl action of the Tits representative give
$$
(w_P\delta_\sigma)(e_Y^*\chi)=e_X^*(\sigma\chi).
$$
Apply the three identities for $P,Q,R$. Since $e_Z^*$ is surjective, the two actions on the pinned character lattice coincide. Faithfulness of the weight representation gives $w_R\delta_{\sigma\tau}=(w_P\delta_\sigma)(w_Q\delta_\tau)$. Cancelling the Galois action gives the claimed identity of labels.

`ConjugatingIsoRoots.square` upgrades conjugation on points to a square of group scheme morphisms over the separable closure. Transporting the root datum shows that the transported roots belong to the finite root set of the embedded torus. Thus both laws of the $a$-data apply. Negation gives the sign condition of `Splitting.factor_mul`. The Galois law and [root transport](SplittingFormulaProof.md) show that the coefficients for $Q$, after the pinned Galois action, are those for $P$ precomposed with $w_P$.

Apply `Splitting.smul_factor` using equivariance of the given section, then `Splitting.factor_mul` and the label identity. In the ambient group the intervening $\sigma(h_Y)^{-1}$ and $\sigma(h_Y)$ cancel between the corrected representatives. Injectivity of the maximal torus inclusion proves equality of the values.
