# The symbol map at one root of the pinned Steinberg group

The module `Langlands.Covering.BrylinskiDeligne.PinnedSteinbergRootSymbol` works in the
namespace `Langlands.Covering.BrylinskiDeligne.PinnedSteinbergDefect`. Fix a split pinning
\(p\) of an affine group scheme over a field \(k\), a Chevalley model \(M\), and a Steinberg
rank \(r\). Write \(\pi\) for `pinnedSteinbergProjection p M r`, from the Steinberg group
`SteinbergGroup k (chevalleySteinbergData D r)` to the rational points. Write \(x_\alpha(t)\)
for the root generators, \(w_\alpha(a)=x_\alpha(a)x_{-\alpha}(-a^{-1})x_\alpha(a)\), and
\(h_\alpha(a)=w_\alpha(a)w_\alpha(-1)\).

Most results assume that \(\pi\) is a universal central extension
(`IsUniversalCentralExtension.{u}`). Some also need a unit \(v\) with \(v^2\ne 1\), which
exists over every field with more than three elements.

## Projections to the model

- `model_projection_rootGenerator`, `model_projection_torusWord`,
  `model_projection_weylWord`: \(\pi\) sends \(x_\alpha(t)\), \(h_\alpha(a)\) and
  \(w_\alpha(a)\) to the images under the pinned isomorphism of the model points
  `M.steinbergX α t`, `M.corootPt α a` and `M.steinbergW α a`.
- `Langlands.GroupScheme.SplitExistence.sl2Weyl_mul_diag`: in \(\mathrm{SL}_2\),
  \(\begin{psmallmatrix}0&1\\-1&0\end{psmallmatrix}\operatorname{diag}(v,v^{-1})
  =\operatorname{diag}(v^{-1},v)\begin{psmallmatrix}0&1\\-1&0\end{psmallmatrix}\).

## The rank-one relation

`weylWord_rootGenerator_weylWord` proves Steinberg's relation (B′) in the pinned
Steinberg group for every root \(\alpha\), every unit \(a\) and every \(z\in k\):
\[
  w_\alpha(a)\,x_\alpha(z)\,w_\alpha(-a) = x_{-\alpha}(-a^{-2}z).
\]
In rank at least two this is not a defining relation of the Steinberg group. The proof
applies `conj_rootGenerator` of `PinnedSteinbergDefectComparison` with
\(g=w_\alpha(a)\), \(\beta=-\alpha\) and \(c=-a^{-2}\). That lemma lifts a conjugation
formula from the rational points to the Steinberg group, given the corresponding formula
on the coroot point at \(v\). Both formulas are checked in the model:

- for root points, `ChevGroup.steinbergW_conj` is the relation (B′) among the model
  points, and `ChevGroup.steinbergW_inv` gives \(w_\alpha(-a)=w_\alpha(a)^{-1}\);
- for the coroot point, `ChevGroup.steinbergW_eq_rankOne` and
  `ChevGroup.rootRankOne_diag` place everything in the image of the rank-one homomorphism
  `M.rootRankOne α`. There
  \((\operatorname{diag}(a,a^{-1})\,s)\operatorname{diag}(v,v^{-1})
  (\operatorname{diag}(a,a^{-1})\,s)^{-1}=\operatorname{diag}(v^{-1},v)\), with \(s\) the
  Weyl matrix. Finally `ChevGroup.corootPt_opposite` identifies the coroot point of
  \(-\alpha\) at \(v\) with that of \(\alpha\) at \(v^{-1}\).

`SteinbergGroup.weylWord_neg` gives \(w_\alpha(-a)=w_\alpha(a)^{-1}\) in the Steinberg
group, so the lifted conjugation is the displayed relation.

## The rank-one homomorphism

- `rootPairData` is the presentation datum of rank one on the index type `Bool`, with
  opposite `not` and no commutator terms. `rootPairData_roots` records that its two
  indices form one pair of opposite roots.
- `rootPairFamily p r α` sends `true` to \(x_\alpha\) and `false` to \(x_{-\alpha}\).
  `rootPairFamily_satisfiesSteinbergRelations` checks additivity, and checks (B′) at
  `true` and at `false` from `weylWord_rootGenerator_weylWord` at \(\alpha\) and at
  \(-\alpha\), using \(-(-\alpha)=\alpha\).
- `rootPairHom` is `SteinbergGroup.evaluate` of this family, a homomorphism from the
  rank-one Steinberg group to the pinned Steinberg group. `rootPairHom_torusDefect` shows
  that it sends the torus defect of `true` (resp. `false`) to the torus defect
  \(h_{\alpha}(a)h_{\alpha}(b)h_{\alpha}(ab)^{-1}\) of \(\alpha\) (resp. of \(-\alpha\)).

## The symbol map

`exists_rootSymbolHom` gives a homomorphism
\(\varphi_\alpha\colon S(k)\to\ker\pi\), where \(S(k)\) is `SymplecticSteinbergK2 k`, with
\[
  \varphi_\alpha\bigl(c(a,b)\bigr)=h_\alpha(a)\,h_\alpha(b)\,h_\alpha(ab)^{-1}
\]
(the value `defect p M r α a b`). The proof composes three maps. The first is
`SteinbergGroup.rankOneTorusKernelMap` for `rootPairData` at `true`, which sends the
symbols into the kernel of the rank-one torus-defect quotient. Then comes the inclusion of
that kernel, and then `rootPairHom`. The image lies in \(\ker\pi\): the kernel of the
rank-one quotient is the normal closure of the rank-one torus defects
(`SteinbergGroup.ker_toTorusDefectQuotient`), and `rootPairHom` sends these to torus
defects of \(\pm\alpha\), which lie in \(\ker\pi\).

In this way the identities (S1)–(S3) of the torus defects at a root, which Matsumoto
deduces from the rank-one case (Proposition 5.5), are transported from the rank-one
Steinberg group.

## Sources

- H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés*,
  Ann. Sci. École Norm. Sup. (4) 2 (1969), registered as
  `matsumoto-1969-sous-groupes-arithmetiques` (SHA-256
  `4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`): the relations
  (R1)–(R3) on printed pp. 22–23, the root cocycle on printed pp. 25–26, and
  Proposition 5.5, proved by reduction to rank one, on printed p. 26.
- R. Steinberg, *Lectures on Chevalley Groups*, AMS 2016, registered as
  `steinberg-2016-lectures-chevalley-groups` (SHA-256
  `e3f9ab93111dd88ff3d944a951f4d39b7e08539f6a9b57f22fba0d9bbc19eb89`): Chapter 6,
  Theorem 8 and the construction preceding Lemma 36 (printed p. 43), for the relations
  (A), (B) and (B′) of the Steinberg group. Among them, (B′) is imposed only in rank one
  (`SteinbergPresentation`).
