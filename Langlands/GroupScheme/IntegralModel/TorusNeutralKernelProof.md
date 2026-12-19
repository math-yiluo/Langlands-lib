# Proof of the neutral torus kernel formula

`torusNeutralKernel` proves
[`TorusNeutralKernelStatement`](TorusNeutralKernel.md). This is the
unramified model comparison used for the torus quotients in Ngô, *Le
lemme fondamental pour les algèbres de Lie*, Lemmas 3.9.4 and 8.2.4.

Take a finite Galois splitting field of the base change of the torus to
the maximal unramified extension. By `torusKottwitzKernel`
(Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, Proposition
11.1.5), it suffices to identify the neutral integral subgroup with the
norm-defined torus Iwahori subgroup for this splitting field.

The relative identity component is smooth with geometrically connected
fibres. Hence `unramifiedTorusConnectedBound` gives one inclusion.
For the reverse inclusion `unramifiedTorusIwahoriConnectedImage` supplies
a smooth model with geometrically connected fibres and a generic
homomorphism whose image on integral points is the Iwahori subgroup.
Every such norm has unit character values. The equivalent normalizations
of the valuation give the same unit kernel, so the image lies in the
integral subgroup of the full model. By smooth homomorphism extension
over the strictly Henselian unramified integers the map extends to the
full model. It factors through the neutral model by geometric
connectedness of the source fibres. Applying the factorization to
integral points proves the reverse inclusion.
