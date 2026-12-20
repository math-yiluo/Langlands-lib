# Removing paired Arthur blocks

In the first virtual difference in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Lemma 7.1.1, pp. 119–120, one removes a general linear parameter and its conjugate dual from an Arthur parameter. `BlockParameterStatement` isolates the character computation at the norm diagonal. It applies to a multiset decomposition with arbitrary multiplicities.

Fix two keys \(x,y\) in a packet table \(B\) and continuous group isomorphisms from their Weil groups to the same local Weil group \(W_E\). Let \(c\) be a quadratic Weil lift, or take the identity action when no lift is specified. A `BlockParameters` \(C\) represents each block by an Arthur representation on \(W_E\). The character of its dual block at \(((w,d),a)\) must equal the character of the original block at
\[
 ((c(w)^{-1},d^{-1}),a^{-1}).
\]
The piece of a block is its associated L-representation obtained by substituting the norm diagonal for \(a\), together with its degree.

Assume the packet table presents both keys. For each key, assume the local blocks occurring there have the catalog characters in the given coordinates (`Compatible`). Let \(\phi,\rho\) be L-representations with the characters obtained by evaluating representatives of the respective keys at the norm diagonal (`AtKey`). Write \(M_x,M_y\) for the multisets of blocks. Suppose that
\[
 M_x=D+M_y+D^{c\vee}
\]
and that \(\beta\) realizes the direct sum of the pieces of \(D\) in the sense of `StandardParameter.Realizes`. Then, on all of \(W_E\times\mathrm{SL}_2(\mathbb C)\),
\[
 \chi_\phi-\chi_\rho=\chi_\beta+\chi_{\beta^{c\vee}} .
\]
The hypotheses specify the block presentations and their compatibility. The assertion does not construct a packet or identify the Langlands parameter of a packet member.
