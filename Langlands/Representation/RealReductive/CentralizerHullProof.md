# Polynomial hulls and split factor of the Levi centralizer

Let \(Z=Z_G(A)\) and let \(M\) be the subgroup of \(Z\) on which every continuous
real multiplicative character has absolute value one. This module proves
`ParabolicPair.leviHull_spec`, `ParabolicPair.exists_integralSplitBasis`,
`ParabolicPair.zeroLeviHull_spec`, and `ParabolicPair.exists_leviProductHomeomorph`.

The commutator \(uH-Hu\) is linear in \(u\) for each \(H\in\mathfrak a\).
Composing with all real linear functionals gives polynomial equations, and the
dual separates vectors, so their common zeros in the ambient hull are precisely
the units commuting with \(\mathfrak a\). The involution reverses products and
fixes \(\mathfrak a\), so it preserves this centralizer. Membership in \(Z\)
is tested by these same equations on the unit image. Consequently the image
of \(Z\) is relatively open by restricting the open image of \(G\) in its hull.
The same membership test shows that the involution of an image point belongs
to the image of \(Z\).

The proof uses these facts to realize \(Z\) as a real reductive group. A vector
in its Lie algebra belongs to \(\mathfrak g\), and its entire exponential curve
commutes with \(\mathfrak a\). Differentiation at zero gives the Lie algebra
commutator equations. Conversely, those equations imply commutation of the
exponential curve with \(\mathfrak a\). The split Lie component of this
realization consists of its self-adjoint central vectors. The maximality
condition in `ParabolicPair.mem_splitPart` identifies that subspace with
\(\mathfrak a\). Transporting a basis along this identification preserves its
ambient weight operators, which gives the required integral weight basis.

For any such basis, a unit commuting with its basis vectors commutes with the
whole split space. Thus the zero-group hull of the realization of \(Z\) equals
`P.zeroLeviHull b`. The character-square hull results give the polynomial
equations, the subgroup and involution properties, and the membership test for
\(M\). Relative openness and stability of the image again follow by restricting
the image of \(G\) to the hull.

For the product, the logarithms of the absolute basis characters give a
continuous map from \(Z\) to \(\mathbb R^d\), with joint kernel \(M\).
On \(\exp X\) for \(X\in\mathfrak a\), the logarithms are the coordinates
\(\operatorname{Tr}(L_{b_i X})\). The map \(X\mapsto
(\operatorname{Tr}(L_{b_i X}))_i\) is injective by positivity of the trace form
on the self-adjoint subspace and is surjective by equality of dimensions.
Inverting this map on the logarithms of \(z\) and exponentiating gives its
continuous split factor \(a(z)\). The \(M\)-factor is \(z a(z)^{-1}\).
For \(m\in M\) and \(a\in A\), the logarithms of \(ma\) equal those of \(a\).
This makes the factor map inverse to multiplication \(M\times A\to Z\).

The centralizer and split factor correspond to Wallach, *Real Reductive
Groups I* (1988), §§2.2.4 and 2.2.6–2.2.7, printed pp. 49–51. The polynomial
equations for \(M\) use the regular-representation weight characters.
