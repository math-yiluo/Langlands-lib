# Comparing two lifts of a word

This is the product step of Kottwitz–Shelstad, *On splitting invariants
and sign conventions in endoscopic transfer*, §3.5, Lemma 3.5.1.
The input is an expression expanded into rank one components and adjacent
pairs. Each component comes with a homomorphism into a common group \(J\).
Both lifts use the same reflection on a rank one component. On an adjacent
pair the ambient lift uses the longest element's representative, and the
folded lift uses the map `FoldedLift.pinned` of Appendix A.

For an adjacent component with label \(i\), `Transports` requires that
\(\mathrm{sc}(h_i)\) be the local highest coroot at two conjugated by the
ambient prefix. This is a condition on the identification of coroots.
The map \(\mathrm{sc}\) has commutative domain, while \(J\) can be
noncommutative.

`compare_prefix` proceeds by induction starting with an arbitrary prefix.
For an adjacent pair, commute its torus factor past the other torus
factors, then use the transport equation and `reflection_eq` to cancel
the local correction. The prefix for the tail now ends in the ambient
lift. Thus at the empty prefix `compare_word` gives
\[
 n'=\mathrm{sc}\left(\prod_{i\in s}h_i\right)^{-1}n
\]
if the adjacent labels enumerate \(s\) without repetition. For the
application, \(s\) indexes inversions of type R3. The construction of
a reduced expression and the identification of its labels with that
set are separate inputs.
