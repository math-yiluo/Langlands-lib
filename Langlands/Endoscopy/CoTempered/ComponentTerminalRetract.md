# The Euler formula hypotheses on a direct summand

This is a formal consequence of functoriality of the normalized Aubert
complex used in AGIKMS, Appendix B, §§B.4–B.5. Let \(K\) be the subgroup
of index two. For a smooth full representation \(A\), `ExactTerminal C A m`
requires admissible degrees, exactness below \(m\), vanishing of the terms
above \(m\), and admissibility of the degree-\(m\) terminal quotient.

`ExactTerminal.retract` transfers all four conditions to \(B\) given
a section \(f:B|_K\to A|_K\) and a retraction \(p\). Functoriality gives
left inverses in every degree, on each individual term, and on the
terminal quotient. Thus the vanishing and admissibility conditions pass
to the subrepresentations. For exactness, a cycle below \(m\) maps by
\(f\) to a cycle and hence to a boundary. The map induced by \(p\) sends
that boundary to the original cycle and preserves boundaries. The reverse
inclusion follows from the square-zero law.

`ExactTerminal.summandRetract` pulls back a `Summands` decomposition by
a topological group isomorphism and conjugates the inclusion and
projection by the supplied equivalence to the desired summand model.
`ExactTerminal.summand` restricts these maps to \(K\) and applies the
retraction argument. The ambient calculation can
therefore be used at the same degree on each of these models.
