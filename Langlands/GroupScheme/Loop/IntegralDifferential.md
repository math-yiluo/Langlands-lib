# Differentiating an integral action on a framed torsor

In the proof of Lemma 3.5.3 of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, p. 44, one differentiates an extension of the generic
centralizer map. This module implements the differential on test schemes
for a framed torsor without choosing a global trivialization on the disc.

Let \(P\) be a left \(G\)-torsor with a commuting integral \(J\)-action
corresponding in the frame to a homomorphism \(\theta:J\to G\).
At a point \(p\) over a disc test \(W\), `displacement` is the unique
element \(d_p(h)\) of \(G(W)\) with
\[
d_p(h)p=h^{-1}p.
\]
The inverse compensates for the convention for the action in the frame.
The torsor difference map gives naturality in \(W\). Commutation of the
actions gives \(d_{gp}(h)=g d_p(h)g^{-1}\), and the frame law gives
\(d_p(h)=\theta(h)\) at the frame over the puncture.

For `differential`, pull \(p\) back along the projection from the split
first-order thickening of \(W\) and evaluate the displacement on an element
of the relative Lie kernel of \(J\). The result belongs to the relative Lie
kernel of \(G\) since displacement at the identity is the identity.
The last three lemmas transport naturality, conjugation and the formula
in the frame to this construction.
