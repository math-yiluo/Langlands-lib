# Descent of the common label comparison

`pairedOrbit` proves [`PairedOrbitStatement`](PairedOrbit.md) by passing
from the graph on representatives in
[`pairedToralLabel`](PairedToralLabelProof.md) to the two
[Levi Weyl quotients](ToralOrbit.md). For a fixed common pinned action
and Levi pair, write \(t_R\) for `toralTransport` over a field \(R\).
The hypotheses `ToralUnits` require both character lattice indices and
\(2\) to be units in the filtered field \(K\) and the graded coefficient
field \(k\).

## Equivalences on orbits

Suppose \(a,b\) act on the respective character lattices and satisfy
\(a_{\mathbf Q}\psi^*=\psi^* b_{\mathbf Q}\). Their inverses satisfy
the same relation by `compatible_inv`. Since the Weyl action on points
uses the inverse, `toralTransport_comp` gives
\[
 t_R(X\circ a^{-1})=(t_R X)\circ b^{-1}.
\]
For \(R=k\), induction on a label list uses the same \(a,b\) in every
entry. This is essential because a single Weyl element acts on the whole
list. `transportLabel_bijective` uses the product of the identity on
rational depths with \(t_k\), then takes the induced equivalence of lists.

For either points or lists, `leviPartnerRight` from
[`ToralCentralizersProof`](ToralCentralizersProof.md) supplies a partner
\(b\) for any Levi Weyl element \(a\) witnessing equality of source
orbits. The displayed identity or its list version then gives equality
of the image orbits. Conversely, `leviPartnerLeft` supplies a partner
\(a\) for a witness \(b\) on the image side. Injectivity on representatives
now gives the original orbit equality. Thus `Quotient.congr` yields both
equivalences. Surjectivity of the quotient projections gives uniqueness
from the formulas on representatives in `mapsToralOrbits_unique` and
`mapsLabelOrbits_unique`.

## The graph and the pinned action

`HasOrbitLabel` is witnessed by representatives satisfying
`HasToralLabel`. The forward direction of `orbitLabel_iff` transports
those witnesses by `pairedToralLabel`. In the reverse direction, pull
back the witnesses by surjectivity on points and lists. Injectivity of
the two orbit maps places the resulting representatives in the specified
orbits. The reverse direction of `pairedToralLabel` gives the label
relation for these representatives.

The two pinned automorphisms attached to a common group element also
intertwine \(\psi^*\). Combining the inverse precomposition formula with
`toralTransport_postcomp` gives
\[
 t_R(s\circ X\circ a^{-1})=s\circ(t_R X)\circ b^{-1}
\]
for every additive endomorphism \(s\) of the values. Applying this formula
to each entry allows \(s\) to depend on the depth, which transport preserves.
The formulas for the orbit maps on representatives give the two action
identities in `pairedOrbit`.

## Two fields

Let \(P,Q\) be filtrations on \(K,L\) with the same graded field \(k\),
with `ToralUnits` also holding over \(L\). Write \(o\sim_P z\) for
`HasOrbitLabel P o z` and similarly for \(Q\). `simultaneousOrbitLabel`
applies `orbitLabel_iff` to both point equivalences \(j_K,j_L\) with
one label equivalence \(f\) over \(k\). Reindexing the existential
quantifier by \(f\) gives
\[
 (\exists z,\ o\sim_P z\ \land\ p\sim_Q z)
 \quad\Longleftrightarrow\quad
 (\exists z',\ j_K(o)\sim_P z'\ \land\ j_L(p)\sim_Q z').
\]
`simultaneousOrbitLift` assumes that for every \(p\) in a specified set
of first-side orbits over \(L\), one can find \(o\) in a specified set
over \(K\) satisfying the left side. It retains that very orbit \(o\)
and applies the forward implication to obtain both matches together.
Existence of the first-side lift remains a hypothesis.
