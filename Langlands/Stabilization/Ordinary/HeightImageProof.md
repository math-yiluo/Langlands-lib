# Images of auxiliary points on the height domain

`Langlands.Stabilization.Ordinary.HeightRows.heightImage` proves
`HeightImageStatement` from `HeightRows`. Assume `ImageCompatible T`.
If the auxiliary tuple \(y\) belongs to the height domain for \(\widetilde Z'\)
and \(x_v\) is an image of \(y_v\) at each \(v\in V\), then the source tuple
\(x\) belongs to the height domain for \(Z\). The proof works for any finite
set of places, without ellipticity or a condition on the infinite places.

## Choice of global component

A global component \(i\) determines a tuple of local indices over \(V\).
`GlobalCentralTorus.domain` chooses a global lift of that tuple using
`GlobalKGroup.onto`. The chosen lift \(j\) need not be unique.
`GlobalCentralTorus.domain_indices_any` proves that the resulting subgroup
is `componentDomain V i`.

Indeed, transport along equality of index tuples gives the same point in
the disjoint union `G.Points V`. At each place the two presentations are
therefore geometrically conjugate by reflexivity. Given a rational character
on \(G_i\), take a matching character on \(G_j\) by `MultipleGroup.exists_match`.
`GlobalKGroup.height_match` in `FrameHeights` identifies the corresponding
height values, and `CharacterMatch.central` in `FrameCharacters` identifies
the restrictions to the common central torus. Thus any functional on the
characters of that torus witnessing the height condition on \(G_j\) also
witnesses it on \(G_i\). Interchanging the presentations gives the converse.

## Comparison on images

Take a lift \(i\) of the source indices and use the designated auxiliary
component. Write \(q:\widetilde G'\to G'\) for the auxiliary projection and
\(r:\widetilde Z'\to Z\) for the central projection. Write \(e_i:Z\to G_i\),
\(e':Z\to G'\) and \(\tilde e:\widetilde Z'\to\widetilde G'\) for the embeddings.
For a group map \(f\), write \(f^*\) for restriction of characters and
\(f_*\) for its real dual `realCharacterDualMap`.

`ImageCompatible` supplies one map \(p:X_F(G_i)\to X_F(G')\) satisfying
`IsCharacterMap T i p` at all places. For each character \(\chi\), the local
condition equates the values of \(\chi\) on \(x_v\) and \(q^*(p\chi)\) on
\(y_v\) in the units of the completion. By `characterNorm_ofPlace`, taking
`placeNorm` and the real logarithm gives the respective local height values.
Summing over \(V\) gives `IsCharacterMap.height_eq`,
\[
  H_{G_i}(x) = (q_* H_{\widetilde G'}(y))\circ p .
\]

Let \(b\in\mathfrak a_{\widetilde Z'}\) witness the auxiliary height condition,
so \(\tilde e_* b = H_{\widetilde G'}(y)\). The central condition is
\(e_i^*\chi=(e')^*(p\chi)\), and the square `T.central.preimage` gives
\(e'\circ r=q\circ\tilde e\). Composing restrictions by `characterRestrict_comp`
and evaluating with \(b\) yields `IsCharacterMap.central_eq`,
\[
  (e_i)_*(r_*b) = (q_*(\tilde e_* b))\circ p .
\]
The right side is the source height by the first identity. Thus \(r_*b\)
is the required witness in \(\mathfrak a_Z\).
