# The absolute word over a rational splitting

`AbsoluteWord.TitsAction.absolute` constructs the geometric normalizer section used in the calculation of Mœglin–Waldspurger I.6.3 (13). The construction applies to a rational splitting `d` of an affine group of locally finite type, over a field extension \(K/F\). It takes a group \(\Lambda\), a root datum action \(r\) and a coefficient action \(c\) through \(\operatorname{Aut}_F K\). The hypothesis on the actions is

\[
  r(g)\,d_{\mathrm{Gal}}(c(g))^{-1}\in W
\]

for every \(g\), with \(W\) the absolute Weyl group. The representative `normalizer` is the value of the canonical Tits section on the Weyl component of \(r(g)\), viewed in \(G(K)\) by `basePoints`.

`compatible` is the subgroup of pairs of root and coefficient actions whose based components agree. It contains a canonical copy of the Weyl group acting trivially on coefficients. `based_iff` proves the compatibility test above by uniqueness of the based representative of a Weyl coset. Here rationality of the splitting makes its Galois action based.

The action on geometric points is induced by the second projection. For the simple lifts its effect is given by `SimpleTitsComparison.smul_titsNormalizerPoint`. The proof of `signs` obtains the effect on the simple coroot signs by squaring, then treats all roots by reflection induction. Opposition preserves the labels and reflection in a simple root conjugates them by the corresponding lift. This supplies both action conditions in the geometric construction of `ReferencePinnedLifts`.

Finally `absolute_law` and `absolute_tits` pull back along the pair \((r,c)\). They give the signed section law with actual coroot signs and the Tits data yielding inversion length. The coefficient action can be nontrivial on the kernel of the root action. Identification with the common diagram of restricted roots remains separate.
