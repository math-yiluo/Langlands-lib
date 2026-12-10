# Compact left word derivatives and translation operators

Let \(K\) be the compact lifted maximal compact subgroup of a finite central
cover and let \(V\) be a real Banach coefficient space. Right smoothness means
that all iterated pointwise derivatives along the lifted compact one-parameter
subgroups are continuous. `coverCompactLeftWordDerivative` applies successive
derivatives to left translation orbits in the supremum norm on \(C(K,V)\).
Uniqueness identifies any family satisfying the left derivative relations with
the canonical family. The mixed word formulas give these left derivatives for a
right-smooth function and show that every left word derivative is right-smooth.

A bounded real-linear operator on \(C(K,V)\) commuting with every compact left
pullback carries each left derivative family to that of the image.
The inversion construction then shows that the image is smooth along the right
translations. Addition and scalar multiplication of the left word derivatives
follow by differentiating the corresponding operations on the translation
orbits.

For each fixed finite basis \(b\) of the real compact Lie algebra and direction
\(X\), `exists_norm_coverCompactRightDerivative_le_left` gives a constant
\(B\ge 0\) such that
\(\|du\|_\infty \le B\sum_i \|D_{\mathrm{left},[b_i]}u\|_\infty\)
for every right-smooth \(u\) and its continuous right derivative \(du\) in
direction \(X\). The proof applies the first-order inversion bound to the
canonical left derivative family and identifies the resulting right derivative
with \(du\) by uniqueness at each point.
