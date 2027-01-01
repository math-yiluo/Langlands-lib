# Realizability of Weil duals by induction on support

`dualImage` asserts that for every bounded constructible arithmetic
complex $K$ on a separated scheme of finite type over a finite field,
the Weil dual of its realization is itself realizable.

Use Noetherian induction on closed subsets $C$ of the original scheme,
allowing all closed immersions with image contained in $C$. On each
such source, `perverseExtensions` reduces the assertion to shifted
perverse cohomology. The condition `hasDualModel` is triangulated, so
finite length and the triangles of short exact sequences in the heart
reduce it further to simple perverse sheaves.

By `simpleStratum`, a simple object is a closed pushforward from its
support of the intermediate extension of an irreducible lisse system
shifted by the dimension of a smooth irreducible affine open. On this
open the equivalence between adic sheaves and condensed modules
identifies the local system, and `irreducibleDualImage` applies.
The intermediate extension restricts to the given object there. The
complement maps into a strictly smaller closed subset because the
support embeds as a closed subscheme and the chosen open is nonempty.
The induction hypothesis handles the restriction to this complement.
The localization lemma combines the two restrictions. Stability under
closed pushforward finishes the simple case.

This proof uses only the description of simple perverse sheaves by
their smooth stratum. It has no weight or purity hypothesis.
