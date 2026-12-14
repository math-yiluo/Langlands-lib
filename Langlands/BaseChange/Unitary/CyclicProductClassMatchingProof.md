# Proof of cyclic product matching on class functions

`cyclicProductClassMatching` proves `CyclicProductClassMatching`. Haar uniqueness gives $c>0$ such that $\kappa_*(c\eta)=\mu^{m+1}$. Multiplying the twisted quotient measure by $c$ preserves compatibility with this scaling of the ambient measure and the original centralizer measure, by the Weil formula.

Write $\Phi=\varphi\circ\kappa^{-1}$ and $g=\operatorname{splitFiberIntegral}(\mu,\Phi)$. In the chart `splitProductFiberChart` the first variable is the ordered product and the other variables are the first $m$ entries. The projection of the compact support onto the latter coordinates bounds the domain of fibre integration uniformly, so the parametric integral is continuous. The other projection bounds its support. The measure identity `measurePreserving_splitProductFiberChart` and Fubini identify pairing $g$ against $q$ with pairing $\Phi$ against $q$ of the ordered product. Consequently $cf$ and $g$ agree against all class functions in the statement.

For $b=P(\delta)$ the ordinary orbit is a continuous image of $K$, hence closed. By `isClosedEmbedding_twistedOrbitFunction_id` the orbit map from the quotient is a closed embedding. Its pushforward of the compatible quotient measure is finite on compact sets by compactness of preimages. It is invariant under conjugation by $j(K)$ because this conjugation comes from right translation on the quotient. Applying `compactConjugationSeparation` to this measure identifies the ordinary orbital integrals of $cf$ and $g$ at $b$.

Finally `cyclicProductOrbitalIntegral_eq_splitFiberIntegral` identifies the latter with the twisted orbital integral of $\varphi$ for the scaled quotient measure. Cancelling $c$ proves the equality for the original measures.
