# Centralizer of the connected fixed subgroup

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§E.4, p. 199 and §E.5, p. 200, identify the dual group of the principal
endoscopic group with \((\widehat G^\theta)^\circ\) via the fixed dual
restriction. Lemma E.5.1 computes its centralizer. The proof of Lemma E.5.2
uses this computation to compare two lifts of a Weil group element.
The PDF is `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## Statement

`Langlands.Endoscopy.Principal.PinnedFixedCentralizerStatement` states the
algebraic assertion of Lemma E.5.1 on complex points. Lean's `G` denotes
\(\widehat G\). The statement ranges over all affine group schemes over
\(\mathbb C\) supplied with `p : SplitPinning G`. This includes connected
reductivity, a split maximal torus, a base of the actual root datum and
trivializations of the simple root spaces. The automorphism
`θ : SplitPinning.Iso p p` carries each pinned vector to the one indexed
by its permutation of the simple roots. There is no order condition on θ.
This formulation isolates the dual group argument from the local field,
the simply connected derived group assumption on the original group in
§E.4, and the choice of L-embedding. It allows every such pinned complex
group, without requiring its realization in an endoscopic datum.

Let \(i:C\to G\) be a homomorphism with \(C\) smooth and affine.
`(endomorphismFixedSubgroup θ.groupIso.hom).IsRepresentedBy i` requires a
monomorphism over the base and equality of subgroup functors. Thus for
every scheme \(T\) over \(\mathbb C\), including nonreduced tests,
\(x\in G(T)\) has a unique lift to \(C(T)\) if fixed by θ and no lift
otherwise. A proper subfunctor of the fixed points cannot serve as \(C\).
Existence of a smooth affine representative is separate.

Put \(H=C^\circ\) by `identityComponent C` and use
`j = identityComponentι C ≫ i`. The conclusion is
\[
 Z_{G(\mathbb C)}\bigl(j(H(\mathbb C))\bigr)=Z(G(\mathbb C)).
\]
Here `rationalPoints.map j` is the group map on sections over the base.
The equality concerns subgroups of the abstract group of complex points.
No torus centralizer or root space calculation enters the hypotheses.
This file states the general equality without proving it.

## Application to a dual restriction

Given `h : PinnedFixedCentralizerStatement` and the representation proof
`hi` above, take `f := fun t => (ξ (SemidirectProduct.inl t)).left`
when the ambient dual group is written as `rationalPoints G`. If `hf`
identifies `Set.range f` with `Set.range (rationalPoints.map j)`, then
`h.of_range_eq θ hi f hf` gives the required centralizer equality for `f`.
The proof rewrites the set under `Subgroup.centralizer` and applies `h`.
It allows any domain universe and requires only equality of images, so
there is no need to identify the two domains definitionally.
