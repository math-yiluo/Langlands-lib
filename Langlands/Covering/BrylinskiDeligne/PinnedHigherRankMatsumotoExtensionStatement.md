# Central extensions with a prescribed Steinberg cocycle in rank at least two

`Langlands.Covering.BrylinskiDeligne.PinnedHigherRankMatsumotoExtensionStatement`
is the surjective half of Matsumoto's Theorem 5.10 for pinned split simply
connected groups of rank at least two. Its hypotheses are those of
`PinnedHigherRankMatsumotoKernelStatement`: an infinite field \(k\), an affine
group scheme \(G\) over \(\operatorname{Spec} k\) with a split pinning \(p\),
`IsSimplyConnected G`, indecomposability of `p.base.cartanMatrix`, and at
least two simple roots in `p.base.support`. For every Chevalley Lie datum
\(D\) on the based root datum of \(p\) and every model \(M\) of those data
over \(k\), the map
`projection = pinnedSteinbergProjection p M .atLeastTwo` goes from the
Steinberg group `SteinbergGroup k (chevalleySteinbergData D .atLeastTwo)` to
the rational points `rationalPoints G`. It sends each Steinberg generator
\(x_\alpha(t)\) to the signed root point of \(M\), transported to \(G(k)\) by
the pinned isomorphism.

The proposition holds for every commutative group \(A\) in the universe
`v`. The file states the theorem and does not prove it.

## The realization condition

For a map \(c : k^\times \times k^\times \to A\), `IsRealized c` asks for a
group \(E\) in the universe `max u v` together with homomorphisms

\[
  \iota : A \to E, \qquad q : E \to G(k), \qquad
  f : \operatorname{St}(k) \to E
\]

(`incl`, `q` and `f` in the Lean text) such that:

- \(\iota\) is injective and \(q\) is surjective;
- the kernel of \(q\) is the image of \(\iota\), and this image lies in the
  center of \(E\), so \(E\) is a central extension of \(G(k)\) by \(A\);
- \(q \circ f\) is the Steinberg projection;
- for every long simple root \(\alpha\) and all \(a, b \in k^\times\),
  \[
    f\bigl(h_\alpha(a)\,h_\alpha(b)\,h_\alpha(ab)^{-1}\bigr) = \iota\bigl(c(a,b)\bigr).
  \]

The element \(h_\alpha(a)h_\alpha(b)h_\alpha(ab)^{-1}\) is
`SteinbergGroup.torusDefect (chevalleySteinbergData D .atLeastTwo) α a b`,
built from the torus word \(h_\alpha(t) = w_\alpha(t)\,w_\alpha(-1)\) with
\(w_\alpha(t) = x_\alpha(t)\,x_{-\alpha}(-t^{-1})\,x_\alpha(t)\). The
additivity relation gives \(w_\alpha(-1) = w_\alpha(1)^{-1}\), so this is
Matsumoto's \(h_\alpha(t) = w_\alpha(t)\,w_\alpha(1)^{-1}\).

The proposition is the conjunction of two cases:

- in symplectic type, `IsRealized c` holds for every
  `c : SteinbergCocycle k A`;
- outside symplectic type, `IsRealized s` holds for every
  `s : SteinbergSymbol k A`.

Here `SteinbergCocycle k A` is the type of maps satisfying Matsumoto's
relations (S1)–(S3): the cocycle identity
\(c(x,y)\,c(xy,z) = c(x,yz)\,c(y,z)\), the normalizations \(c(1,1) = 1\)
and \(c(x,y) = c(x^{-1},y^{-1})\), and \(c(x,y) = c(x,(1-x)y)\) for
\(x \ne 1\). `SteinbergSymbol k A` is the type of maps that are
multiplicative in each argument and send \((a, b)\) with \(a + b = 1\) to
\(1\), which are Matsumoto's relations (S°1)–(S°3). These are Matsumoto's
groups \(S(k^\times, A)\) and \(S^0(k^\times, A)\) of Steinberg cocycles and
bilinear Steinberg cocycles.

The set of long simple roots and the symplectic-type condition are the ones
of `PinnedHigherRankMatsumotoKernelStatement`. A simple root \(\alpha\) is in
the set when \(|\langle\beta,\alpha^\vee\rangle| \le |\langle\alpha,\beta^\vee\rangle|\)
for every root \(\beta\), with `p.rootDatum.pairing a b` read as
\(\langle\alpha,\beta^\vee\rangle\). Symplectic type means that the based
Cartan matrix is `CartanMatrix.C n` after reindexing for some \(n \ge 2\)
(`FiniteCartanMatrix.HasCartanMatrix`). This includes type \(B_2\), whose
Cartan matrix is that of \(C_2\) after reindexing.

The file declares `SplitPinning.isReduced` a local instance so that
`chevalleySteinbergData D .atLeastTwo` elaborates. The instance is the
reducedness of the root datum of the pinning, a proposition, so the Steinberg
group named in the statement is the one in the type of
`pinnedSteinbergProjection`.

## Relation to Theorem 5.10

Matsumoto's §5 fixes a central extension \(E\) of \(G(k)\) by \(A\). After
Steinberg, there are lifts \(\tilde x_\alpha\) of the root subgroups to \(E\)
satisfying the Steinberg relations (R1) and (R2) (printed p. 23). By the
remark after the definition of the root cocycle (printed p. 26), which rests on
Lemma 5.2 (c), these lifts are determined by \(E\). The Steinberg cocycle
at a root \(\alpha\) is
\(c_\alpha(s,t) = \tilde h_\alpha(s)\,\tilde h_\alpha(t)\,\tilde h_\alpha(st)^{-1}\),
where \(\tilde h_\alpha\) is formed from the lifts as \(h_\alpha\) is formed
from the root elements.

The lifts define a homomorphism from the Steinberg group to \(E\) over the
projection. It sends \(h_\alpha(a)h_\alpha(b)h_\alpha(ab)^{-1}\) to
\(c_\alpha(a,b)\), viewed in \(E\). Conversely, a homomorphism
\(f\) as in `IsRealized` gives lifts \(f \circ x_\alpha\) satisfying (R1) and
(R2), and these are Matsumoto's lifts by their uniqueness. So
`IsRealized c` says that \(E\) is a central extension of \(G(k)\) by \(A\)
whose Steinberg cocycle at every long simple root is \(c\).

Matsumoto calls the cocycle at a long simple root the Steinberg cocycle
\(c_E\) of the extension (printed p. 29). He justifies the choice there: outside
symplectic type, Lemma 5.4 and Proposition 5.7 make the cocycles at roots of
the same length equal, and in symplectic type the simple system has a single
long root. So requiring the identity at every long simple root says no more
than \(c_E = c\).

Theorem 5.10 states that \(E \mapsto c_E\) is an isomorphism from
\(H^2(G(k), A)\) onto \(S(k^\times, A)\) in symplectic type and onto
\(S^0(k^\times, A)\) otherwise. The injectivity and the fact that \(c_E\)
lies in the target group are proved in §5. What is left after the statement
of the theorem is that every element of the target is some \(c_E\); this is
the content of the present proposition. Matsumoto proves it in §§6–7 by
constructing the extension, starting from a central extension of the
extended Weyl group.

## Source

H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés*, Ann. Sci. École Norm. Sup. (4) 2 (1969), 1–62. The registered
source is `matsumoto-1969-sous-groupes-arithmetiques`, with PDF SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.
Printed page \(n\) is PDF page \(n+1\).

- Printed pp. 22–23: the Steinberg relations (R1)–(R3), Steinberg's
  results on the group defined by (R1) and (R2), the infinite-field
  hypothesis, and the lifts \(\tilde x_\alpha\) to a central extension.
- Printed pp. 25–26: the root cocycle \(c_\alpha\), uniqueness of the
  lifts, Lemma 5.4, and Proposition 5.5 with (S1)–(S3).
- Printed pp. 28–29: Lemma 5.6 with (S°1)–(S°3), Proposition 5.7, and the
  definition of the Steinberg cocycle \(c_E\) at a long simple root.
- Printed p. 30: Theorem 5.10, followed by the sentence reducing its proof
  to the surjectivity of \(E \mapsto c_E\).
- Printed pp. 33–47: §§6–7, the proof of that surjectivity.
