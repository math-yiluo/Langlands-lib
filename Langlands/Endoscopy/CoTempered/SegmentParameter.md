# L-characters of the rearranged multisegments

`SegmentParameterStatement` translates the character calculation of `StandardParameterStatement` to the multisegments used for standard modules. The arrangement of the segments is the one in Tadić, *On reducibility and unitarizability for classical p-adic groups, some general results*, Proposition 1.3, p. 429, as used in AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Lemma 7.1.1, pp. 119–120.

Write \(A(s)\) for a segment's L-representation. `SegmentParameters` requires its degree to be the product of the degree of the cuspidal label and the segment length. For a negative midpoint, it requires the character at the opposite segment, formed by negating the midpoint and dualizing the label, to be that of \(A(s)^{c\vee}\). Here \(c\) acts by the specified quadratic lift or by the identity. For a multisegment \(m\), let \(A(m)\) denote the multiset of the \(A(s)\) with their degrees. The predicate `Standard` for \((\phi,m,\tau)\) is a direct sum presentation of \(\phi\) by \(\tau\), \(A(m)\) and the conjugate dual of \(A(m)\).

Let \(d_0\) contain the segments of \(d\) of midpoint zero. Let \(d_+\) consist of the positive ones together with the opposites of the negative ones. Assume that \(\beta\) realizes the direct sum of \(A(d)\), and that `Standard` holds for
\[
 (\tau',d_0,\tau),\qquad(\phi,m,\tau),\qquad(\phi',m+d_+,\tau').
\]
Then the character difference on the whole Langlands group is
\[
 \chi_{\phi'}-\chi_\phi=\chi_\beta+\chi_{\beta^{c\vee}}.
\]
These are hypotheses on L-representations. The statement itself does not identify the correspondence for the underlying smooth representations.
