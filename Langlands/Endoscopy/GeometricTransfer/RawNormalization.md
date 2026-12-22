# One-datum transfer and the measured quotient

`RawNormalization.rawTransfer` constructs the nonarchimedean quotient map from existence of raw matches, determination by the selected stable evaluations and constancy of the projected discriminant on geometric classes. It uses the regular matching diagram of `SimultaneousTransfer` and the unnormalized integrals of [`Transfer.Matching`](../Transfer/Matching.md). The conventions are those of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.4, pp. 34–35, and Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §§4.5, 5.5. For the ordinary discriminant ratio see Langlands–Shelstad, *On the definition of transfer factors*, §3.6.

## Source and target

Write $D_G,D_H$ for the **square roots** of the absolute moving determinants, with the twist included on the source. The auxiliary point $\delta_1$ projects to $\delta$. For a source point $p$, let $i_p$ be the rational index of the neutral centralizer in the full stabilizer. `source_index` applies the quotient integration identity with compatible component measures to obtain

$$i_p^{-1} I(p,\omega,f) = D_G(p) O(p,\omega,f).$$

The integral $I$ uses the neutral centralizer and $O$ the full stabilizer. Both use $\omega(g)$ at $g^{-1}pg$ in twisted notation. `omega_trivial` uses the transformation of the nonzero factor on a matching pair to show that $\omega$ is trivial on the entire stabilizer. The target tests still transform by $\lambda_1^{-1}$ and have compact support modulo the kernel. `stable_row` uses covariance at the identity to change the transversal, then extracts $D_H(\delta)$ from the sum over rational classes. This last step uses `StableDiscriminant`, which `of_matching` extracts from the one-datum `Transfer.MatchingStatement` if available.

## Row comparison and descent

`connected` uses matching covariance at the identity to replace the simultaneous row's chosen representatives by any transversal. `raw_row` applies the source index formula term by term. Multiplication of the raw row by $D_H(\delta)$ cancels the denominator in $\Delta_{IV}=D_G(p)/D_H(\delta)$, since the projected discriminant is nonzero. The common $d(\theta^*)^{1/2}$ stays in the row. The non-discriminant factor is the given MW factor. The argument also works when the matching locus is empty.

`matches_iff` therefore equates raw matching for every choice of transversals with the fixed simultaneous equations. `rawTransfer` descends the latter equations to a linear map. `rawTransfer_unique` identifies it with any map satisfying the simultaneous rows. `rawTransfer_measured` identifies raw matching of a pair of tests with equality of their quotient classes after transfer with the respective Haar vectors. Existence of matching tests and the analytic determination hypothesis are inputs here.
