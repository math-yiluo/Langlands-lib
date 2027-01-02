# Comparing measured transfer entries on a common test

This is a test-function criterion for comparing the measured entries in
James Arthur, *A stable trace formula II. Global descent formulas*, (2.8),
p. 25, and §6 (6.6)–(6.9), pp. 79–82. It uses the ordinary transfer rows
of *A stable trace formula I. General expansions*, (7.3), p. 94. The
criterion leaves the comparison of transferred tests as a hypothesis.

For a measured presentation $X$ and test transfer $P$ from its
descendant, `Transfers` relates an ambient test $f$ to a stable-side test
$g$. There must be an ordinary test $t$ on the component of the lift,
with regular germ equal to that of $f$ under descent, such that $P$
matches $t$ with $g$.

Suppose the quotient has simply connected derived group and a measured
line over $e$ has ordinary index $i$ and scale $z$. Fix a stable label
$b$ whose transfer image, if present, is unipotent. Suppose further
that $I_e(f)=1$ and that $f$ kills all the other transported vectors on
the support of the row for $b$. Then `Line.read_transfer` identifies the
stable evaluation at $g$ with the measured evaluation of the row.
Indeed, the germ identity gives value $z$ at $i$ and zero at the other
indices in the selected component on the row support. Component support
of $t$ gives zero on the remaining unipotent indices. Thus $z^{-1}t$
isolates $i$. Scaling back recovers $z P_{b,i}$, which is exactly the
measured value by `Line.evaluate`.

For two aligned lines over one admissible label in their common
semisimple class, `Line.joint` uses elliptic variation to give such an
$f$ simultaneously for the two finite rows. If the corresponding stable
evaluations can be related by a fixed scalar for every admissible test,
`Line.transfer_eq` gives the same scalar relation between measured
entries. `Line.transfer_zero` uses the same presentation twice and the
empty second list to deduce vanishing from the single-test criterion.
