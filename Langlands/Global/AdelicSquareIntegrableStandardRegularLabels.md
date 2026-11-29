# Regular exponent labels from the inducing sign criterion

`squareIntegrableStandardRegularLabelsReduction` proves
`SquareIntegrableStandardRegularLabelsReductionStatement`. Its two
premises are the automorphic exponent decomposition and the sign
criterion for square-integrable inducing forms. In a fixed standard
family over a number field in universe zero, use a maximal compact
that serves the minimal parabolic and has maximal compact intersections
with the standard Levis. The Weyl group is finite, the split component
factors into the maximal split torus are monic, and automorphy uses a
closed matrix representation and a smoothness presentation. For a
form in \(A^2_{P_I}\), the conclusion is the degree-bounded and
subunitary regular label expansion along every target of this family.
The number of labels and the degree have simultaneous bounds.

The proof obtains automorphy of each \(C_Q\phi\) with \(Q\le I\) and
decomposes it into automorphic generalized exponent components.
It discards the zero components, preserving the sum. Each remaining
component lies in the positive split translate span of the original
constant term by `mem_translateSpan_of_sum`. The inducing sign premise
therefore applies to its label. The proof takes the supremum of the
polynomial degrees first across the finite label set and then across
the finite set of source parabolics. `standardRegularExponentLabels`
uses these signed inducing decompositions to produce the affine
expansion in the regular chamber.

This is the passage from the decomposition of inducing constant terms
and the sign from Mœglin–Waldspurger, *Spectral Decomposition and
Eisenstein Series*, I.3 and I.4.11, to the regular-chamber exponent
inclusion of Lapid, *On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, (13) and Lemma 6, printed p. 322.
