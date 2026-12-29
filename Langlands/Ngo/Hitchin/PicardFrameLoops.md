# Gluing with prescribed Picard loop classes

Write \(U\) for the complement of the marked fibres on the family curve.
Given a Picard torsor \(B\) and a section \(v\) over \(U\), `frameLoops`
records the tuple of local Picard classes obtained using this frame.
For a fixed tuple \(z\), `frameLoopsEquiv` gives a bijection

\[
  \operatorname{Isom}(\operatorname{loopGlue}(z),B)
    \simeq \{v\in B(U)\mid \operatorname{frameLoops}(B,v)=z\}.
\]

This is a refinement of the description of the Picard stack by local
modifications. It keeps the individual comparisons, as needed when
counting morphisms. The hypotheses are those of the local Picard
classification in `DiscLoopFactors`, including the reference data for
the coordinates and the affine, flat, locally finitely presented
centralizer.

The proof first works with an abstract patch equivalence and a discrete
classification of the local modifications. Inverting a comparison gives
an arrow into the glued object. `DiscFrames.intoGlueEquiv` splits this
into an open identification and a map of modifications. We orient the
frame from the reference to the open restriction. With this convention,
transport along its inverse gives exactly `DiscFrames.onDisc` at each
mark. Under the discrete classification the map of modifications amounts
to an equality of labels. This gives `DiscFrames.frameLabelEquiv`.

For torsors, pullback adjunction turns an open section into a section of
the restricted torsor. Trivializing with this section and the given
reference section identifies the two open torsors. Applying the abstract
equivalence now gives the displayed bijection. Allowing all tuples gives
`exists_loopGlue_iff`.

Finally `exists_loop_marks` applies the common open of `exists_picard_marks`
on an integral smooth separated Noetherian curve over an algebraically
closed field, evaluated on that field. Assume the surjectivity hypotheses
of `exists_picard_marks` and a regular torus chart with character group
\(M\) finite free over \(\mathbb Z\). A generically regular parameter and a
finite family of Picard torsors admit a common finite enlargement of
any initial set of closed marks. At every further finite enlargement
by closed points each torsor is isomorphic to a glued tuple, for every
choice of coordinates and integral reference frames. The tuples may
depend on all these choices.
