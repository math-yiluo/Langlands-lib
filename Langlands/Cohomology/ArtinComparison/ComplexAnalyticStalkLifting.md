# Lifting stalk generators from a quotient

Let \(q\colon F\to G\) be a morphism of holomorphic modules and let \(F\)
be of finite type. Suppose the map on global sections is surjective and
that the kernel of \(q_x\) is contained in \(aF_x\) for a nonunit germ
\(a\) at \(x\). A finite family of global sections generating \(G_x\)
then lifts to a family of global sections generating \(F_x\).
`ComplexAnalyticStalkLiftingStatement` expresses these families as maps
from a finite free sheaf, with the lift factoring the given map to \(G\).

The proof uses the universal property of the free sheaf to lift each
section. If \(N\subset F_x\) is the image of the lifted family,
surjectivity of its composite into \(G_x\) gives
\(F_x=N+\ker q_x\). The holomorphic stalk ring is local, so
\(\ker q_x\subseteq aF_x\subseteq\mathfrak m_x F_x\). Finite type of
\(F\) gives finite generation of its stalk. Nakayama's lemma applied to
\(N\) now gives \(N=F_x\). The module transfers finite generation from
the commutative-ring-valued stalk to the ring-valued stalk using the ring
equivalence and its compatibility with scalar multiplication.

This is the local lifting step in the proof of Serre's Lemme 8 in
*Géométrie algébrique et géométrie analytique*, n° 16, where \(a\) is
a local equation for a hyperplane through \(x\).
