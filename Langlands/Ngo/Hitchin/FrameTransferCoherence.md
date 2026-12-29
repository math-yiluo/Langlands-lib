# Coherent restriction of the quotient by frames

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and
Proposition 4.5.7 (pp. 62–63), uses changes of frame to present the
Picard stack. Here we check the coherence of this presentation under
change of test over a fixed field-valued parameter. We assume smooth
coefficients and a `RigidifiedRepresentation` $E$.

For $f:S\to T$, `frameTransferIso` compares two functors out of the
unframed Picard groupoid over $T$. The first pulls back along $f$ and
then takes the frame quotient object. The second takes the quotient
object before pulling back. The components are `frameTransferQuotient`.
Naturality follows by projecting the underlying torsor arrows to the
original total space and using `frameTransfer_natural`. Arrows into a
pullback torsor are determined by this projection.

`frameTransferIso_id` compares the transfer along an identity with the
unit isomorphisms on both groupoids. `frameTransferIso_comp` compares
transfer along $R\to S\to T$ in one step with successive transfers,
including the two composition constraints. In the second proof we
compose with the isomorphism from the iterated restriction to the single
restriction, then project. The projection of this isomorphism is the
composite of the projections. The resulting identities are precisely
`frameTransfer_id` and `frameTransfer_comp` on total spaces.
