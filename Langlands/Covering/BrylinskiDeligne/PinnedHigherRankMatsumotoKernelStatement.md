# Matsumoto's kernel for pinned groups in rank at least two

`Langlands.Covering.BrylinskiDeligne.PinnedHigherRankMatsumotoKernelStatement`
is the proposition for an infinite field \(k\) and an affine group scheme \(G\)
over \(\operatorname{Spec} k\) with a split pinning \(p\). It assumes
`IsSimplyConnected G`, indecomposability of `p.base.cartanMatrix`, and at
least two simple roots in `p.base.support`. For every Chevalley Lie datum
on the based root datum of \(p\) and every model \(M\) of those data over
\(k\), the map is `pinnedSteinbergProjection p M .atLeastTwo`. It evaluates
the Steinberg generators on the signed root points of \(M\) and transports
them by the pinned isomorphism to \(G(k)\).

## The long simple roots

The Library's `pairing a b` is \(\langle\alpha,\beta^\vee\rangle\) for the
roots indexed by `a` and `b`. A simple root \(\alpha\) belongs to the set in
the statement if, for every root \(\beta\),

\[
  \bigl|\langle\beta,\alpha^\vee\rangle\bigr|
  \le \bigl|\langle\alpha,\beta^\vee\rangle\bigr|.
\]

In a Weyl-invariant Euclidean realization, both absolute values have
numerator \(2|(\alpha,\beta)|\), with denominators \((\alpha,\alpha)\) and
\((\beta,\beta)\) respectively. A long root satisfies the comparison for
every \(\beta\). The long roots span the real root space, since their span
is a nonzero Weyl-invariant subspace of the irreducible reflection
representation. A short root thus has nonzero inner product with some long
root, which gives a strict inequality in the opposite direction. When all
roots have one length, every simple root belongs to the set.

## The symbol groups and the kernel

Symplectic type means that there are \(n\ge 2\) and an equivalence \(e\)
from the simple root indices to `Fin n` such that the Cartan entry at
\((i,j)\) is `CartanMatrix.C n (e i) (e j)` for all \(i,j\).
This is `FiniteCartanMatrix.HasCartanMatrix` applied to the based
Cartan matrix and `CartanMatrix.C n`. It includes the rank-two Cartan
matrices of types \(B_2\) and \(C_2\), which agree after reindexing.
In the usual \(C_n\) simple system \(e_i-e_{i+1}\) and \(2e_n\), the
root \(2e_n\) is the unique long simple root. It corresponds to the
last index of `CartanMatrix.C n` in the root-first pairing convention.

In symplectic type, `SymplecticSteinbergK2 k` is Matsumoto's abelian group
\(S(k)\) on symbols \(c(a,b)\) for \(a,b\in k^\times\). Its defining
relations (S1)–(S3) are the cocycle identity, normalization at \((1,1)\)
and simultaneous inversion of the two arguments, and
\(c(a,b)=c(a,(1-a)b)\) for \(a\ne 1\). In the other types,
`MilnorK2 k` is the multiplicative form of the tensor product of the
unit group with itself over \(\mathbb Z\), modulo the Steinberg relations.
Its symbols satisfy (S°1)–(S°3), namely multiplicativity in each argument
and \(\{a,1-a\}=1\) for \(a\ne 1\). They give Matsumoto's \(S^0(k)\).

In each case `SteinbergGroup.HasMatsumotoKernel` asserts centrality of the
kernel and gives one multiplicative equivalence from the symbol group to
that kernel. For every long simple root \(\alpha\) and every pair of units
\((a,b)\), the image of the symbol, viewed in the Steinberg group, is
\(h_\alpha(a)h_\alpha(b)h_\alpha(ab)^{-1}\). The torus word
`SteinbergGroup.torusWord` is \(h_\alpha(a)=w_\alpha(a)w_\alpha(-1)\).
The additivity relation gives \(w_\alpha(-1)=w_\alpha(1)^{-1}\), which
matches Matsumoto's formula for \(h_\alpha\).

Theorem 5.10 evaluates an extension at its cocycle at a long simple root.
Applied to the push-outs of the Steinberg extension, this identifies the
symbol \(c(a,b)\) of Corollary 5.11 with the torus defect of the Steinberg
extension. Matsumoto's choice before Lemma 5.8 uses the unique long simple
root in symplectic type. Lemma 5.4 and Proposition 5.7 give equality of
the cocycles at roots of the same length in nonsymplectic type, so the
same equivalence serves every long simple root.

## Source

H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés*, Ann. Sci. École Norm. Sup. (4) 2 (1969), 1–62. The registered
source is `matsumoto-1969-sous-groupes-arithmetiques`, with PDF SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.

- Printed p. 13 (PDF p. 14) defines symplectic type. Printed pp. 22–23
  (PDF pp. 23–24) specify the split simply connected setting, the central
  kernel of the Steinberg extension, and the infinite-field hypothesis.
- Printed pp. 25–26 (PDF pp. 26–27) define the root cocycle and give
  Lemma 5.4. Proposition 5.5 starts on printed p. 26 (PDF p. 27) and
  states (S1)–(S3). Lemma 5.6 on printed p. 28 (PDF p. 29) states
  (S°1)–(S°3).
- Proposition 5.7 and the choice of a long simple root before Lemma 5.8
  are on printed pp. 28–29 (PDF pp. 29–30). Theorem 5.10 and
  Corollary 5.11 are on printed pp. 30–31 (PDF pp. 31–32).
