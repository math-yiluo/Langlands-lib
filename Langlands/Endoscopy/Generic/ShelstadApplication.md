# Archimedean application with a specified parameter and Whittaker datum

`Langlands.Endoscopy.Generic.ShelstadApplicationStatement` specializes the
conditional spectral argument of `ShelstadStatement` to
`ContinuousConjecture`. This is the archimedean input in Atobe–Gan–Ichino–
Kaletha–Mínguez–Shin, Appendix D.1, p. 180.

Fix the Whittaker datum `w` and a `TemperedParameter` of archimedean kind.
Use its component presentation `C` and a `PacketPairing` on a nonempty
finite set of members. For each member take an action on a normed complex
space and its induced action on smooth vectors with the topology of iterated
Lie derivatives. The packet conjecture uses these smooth globalizations,
`w.U`, `w.χ` and the traces of the given component representations. The
statement is uniform in the Weil group, so `RealParameter` and
`ComplexParameter` can both be used.

The map $t$ takes representatives to the centralizer of the parameter,
with $C.\mathrm{proj}\circ t$ surjective. Assume distinct initial labels,
spectral ratios on these representatives and normalized factors equal to
one on every generic member. Give a generic basepoint $i_0$ and an
isomorphism class identification of each component representation with the
line obtained by dividing its initial label by the basepoint label. These
inputs encode the conventions of Shelstad, *Tempered endoscopy for real
groups III*, Corollary 11.1, pp. 38–39, and Theorem 11.5 and Corollary
11.6, p. 42. Genericity in the inputs uses `Archimedean.IsGeneric`.

The conclusion is D.1.1 for the specified pairing and actions. The
implication does not supply the generic basepoint, the spectral results,
or the identifications of data needed when applying them. In particular a
complex specialization needs those comparisons for the corresponding real
group. The Lean hypotheses allow general representatives and actions, so
the identification with the actual semisimple representatives, parameter
and packet is part of an application.
