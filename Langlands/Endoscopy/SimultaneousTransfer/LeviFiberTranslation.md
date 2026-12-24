# Central translation of rational classes in a Levi chart

`LeviFiberTranslationStatement` concerns twisted Levi coordinates over a
nonarchimedean local field of characteristic zero, under the affineness
and local finite type assumptions of `LeviClassDescentStatement`. The
Levi structure morphism is also assumed affine.

Let \(j\) be the chart, \(p\) a regular geometric Levi point in a
`GeometricChamber` \(C\), and \(z\) a rational point of the scheme center
of the Levi. Assume the ambient geometric class of \(j(p)\) is Galois
invariant. Both \(j(p)\) and \(j(zp)\) must be regular, where we extend
\(z\) to the algebraic closure in the second expression.

Suppose \(m_i\) are rational Levi points in the rational part of \(C\),
and that \(j(m_i)\) represent the rational twisted conjugacy classes in
the ambient rational fiber of \(j(p)\), once each. Then \(j(zm_i)\)
represent those in the ambient rational fiber of \(j(zp)\), once each.
The index type may be empty. Both \(m_i\) and \(zm_i\) are toral in the
sense of the chart. The two ambient twisted centralizers on rational
points coincide and lie in the image of the rational Levi group.

No chamber condition is imposed on the translated points. This permits
the comparison to start in a region where geometric conjugators are
forced into the Levi and end outside that region. The statement isolates
the class comparison needed for central translations as in Xu, *On the
cuspidal support of discrete series for p-adic quasisplit Sp(N) and
SO(N)*, Appendix C, lines 2702–2738 of `1504.08364.tex`. It is an
internal consequence of Levi descent and makes no assertion about
transfer factors or Haar measures.
