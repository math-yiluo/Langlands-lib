# Coordinates on the nilradical coinvariants of compact induction

For a minimal parabolic and a compact pair module \(E\), write \(F\) for the
module induced from \(E\). PBW multiplication inside
\(\mathfrak q=\mathfrak n_{\mathbb C}\oplus\mathfrak a_{\mathbb C}\)
puts the nilradical first, so that \(F\) has linear coordinates
\(U(\mathfrak n_{\mathbb C})\otimes U(\mathfrak a_{\mathbb C})\otimes E\).
`nilradicalProjection` applies the augmentation on the first factor. It
is surjective by inserting a unit in that factor.

The projection kills the images of all nilradical Lie operators. In the
quotient by their span, each nilradical enveloping element acts by its
augmentation, by induction on its expression in the Lie generators.
Thus inserting a unit after projecting preserves the class of every
PBW tensor. `nilradicalCoordinates` identifies \(F/\mathfrak n_{\mathbb C}F\)
with \(U(\mathfrak a_{\mathbb C})\otimes E\).

The construction implements the compact induction quotient in the
subquotient argument of Wallach, *Real Reductive Groups I* (1988), §3.5.
