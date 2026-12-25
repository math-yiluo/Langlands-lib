# Proof of the singular descent criterion

`singularGermDescent` first applies `OrbitalGerm.transferGerm`. This both
restricts the transpose to a map \(I\) between the local distribution
spaces and gives a set in \(H\) on whose regular span \(gC^*=C^*h\).
Put \(W=\sum_k d_k Q_k\). On intersecting that set with the set of
validity of the expanded identity, the identity becomes

\[
 P(Ih(e_i))+r_i=W(h(e_i))+\sum_k d_k s_{k,i}.
\]

Cancellation in this equality makes agreement of the diagonal terms
equivalent to agreement of the higher terms at every such regular index.
The singular formula applied to \(h(e_i)\) therefore yields the required
eventual identity for the higher terms.

Conversely, suppose the higher terms agree eventually on the regular
locus. The kernel of \((P\circ I-W)\circ h\) contains all regular
evaluations there on some set in \(H\), hence their span.
`OrbitalGerm.regularLift` lifts each local distribution for \(H\) to
an element of this span under \(h\). Evaluating the kernel identity on
that lift proves \(P(I\delta)=W(\delta)\) for every such distribution.
The lifting step uses detection on the regular locus. It requires no
single neighborhood valid for all ambient tests.
