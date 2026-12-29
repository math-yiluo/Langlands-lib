# Opposite endpoints on one cuspidal line

In the use of AGIKMS, §7.5, pp. 131–132 and Appendix C, Theorem C.4.4(1), pp. 175–176, a segment has to interact with an actual GL representation at one end and a reflected action at the other. `StarSegmentLinesStatement` is an internal identification of those singleton factors with segment heads.

Fix a positive rank $n$ over a finite extension of $\mathbb Q_p$ and a smooth supercuspidal representation $A$ of $\mathrm{GL}_n$. Write $b$ for `StarLinearSegment.line T hn A`, the datum given by its isomorphism class. The field automorphism $c$ and its inverse are continuous. Let $a$ be the GL automorphism obtained by field transport along $c$ and inverse transpose. Assume $A\simeq a^*A$.

For any actual smooth $S$ equivalent to the twist $A|\det|^s$ with $s$ real, $S$ realizes the singleton at $b|\det|^s$ and $a^*S$ realizes the singleton at $b|\det|^{-s}$. Here `StarLinearSegment.Realizes` requires an equality of the actual rank with the degree of the segment and the predicate `IsSegmentHead` on the transported representation. This keeps the original actions available for restriction to Levi subgroups. The hypothesis on $A$ is explicit.
