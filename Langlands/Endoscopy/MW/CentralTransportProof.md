# Correcting a comparison at a pinning

`centralTransport` proves `CentralTransportStatement`. First choose a pinned isomorphism $a$ from the source to the target using an equivalence of based root data obtained by aligning the tori and bases. Apply the inner correction theorem of `PinnedTwistProof` to the target automorphism $E\circ a^{-1}$. Composing the pinned correction with $a$ gives an alignment of $E$.

Pinned isomorphisms are closed under inversion. Indeed, compose with a pinned isomorphism in the reverse direction. The composite is a pinned automorphism and hence, by `pinned_rigid`, the lift of its based projection. The lift of the inverse projection undoes that composite. It follows that two alignments yield a pinned inner automorphism on the target. Its projection is trivial, so it is the identity and the ratio of the corrections lies in the centre.

Write $J=\operatorname{Int}(g)\circ E$ for an alignment and $y=gE(x)s\beta(g)^{-1}$. The right-action hypothesis and the rule for transporting inner automorphisms give
$$
J\circ\operatorname{ad}_x=\operatorname{ad}_y\circ J.
$$
The criterion in `CentralFibreProof` and the pinned inverse show that $x$ is in the source fibre exactly when $y$ is in the target fibre. The formula for $y$ is a bijection on all points, so it restricts to an equivalence of fibres. Conjugation by a central element $z$ becomes conjugation by $J(z)$, and $J$ gives an isomorphism on centres. Thus the equivalence descends to the quotients.

Changing the correction conjugates the output by a central element, leaving its class unchanged. Every class has a representative, proving uniqueness. A preliminary conjugation by $v$ is absorbed by replacing the correction $g$ with $gv$. For a second comparison $(D,t)$, a correction $w$ for the composite splits into the first correction $g$ and the second correction $wD(g)^{-1}$. Substitution gives the composite shift $D(s)t$ and exactly the corrected formula for $w$.
