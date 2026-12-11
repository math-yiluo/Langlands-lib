# The differential of the identity and of `g ↦ s(g)⁻¹`

This module, namespace `Langlands.RealReductive.RealReductiveGroup`, studies the automorphisms
\(\sigma\) of a real reductive group \(G\subset\mathbb A^\times\) allowed in the Lefschetz relation
`Langlands.RealReductive.EulerPoincareCasimirCommutatorStatement`, together with a linear map
\(D\) of \(\mathfrak g\) satisfying \(\sigma(\exp X)=\exp(DX)\). It shows that \(D\) is an
involutive Lie algebra automorphism preserving the Cartan decomposition
\(\mathfrak g=\mathfrak k\oplus\mathfrak p\) and compatible with the adjoint representation, and
it rewrites the Lefschetz determinant \(\det(1-P\operatorname{Ad}(k^{-1})D_{\mathbb C}\mid
\mathfrak p_{\mathbb C})\) as a determinant on \(\mathfrak g_{\mathbb C}\).

## The hypothesis

`IsIdOrInvolutionInverse R σ` is the hypothesis on \(\sigma\) in the statement above, verbatim:
\(\sigma\) is the identity, or there is an involution \(s\) of \(\mathbb A\)
(`Langlands.Shimura.AlgebraInvolution`: linear, unital, reversing products) commuting with the
Cartan involution \(\dagger\) such that \(\sigma(g)=s(g)^{-1}\) in \(\mathbb A^\times\) for all
\(g\in G\).

## The differential

- `coe_diff_of_refl`: if \(\sigma\) is the identity, then \(DX=X\).
- `coe_diff_of_involution`: if \(\sigma(g)=s(g)^{-1}\), then \(DX=-s(X)\) in \(\mathbb A\).

Both compare derivatives at \(t=0\) of curves in \(\mathbb A\) (with its normed structure as a
finite-dimensional real algebra), using `hasDerivAt_toUnits_exp_smul`: the curve
\(t\mapsto\exp(tX)\) has derivative \(X\) at \(0\). For the identity, \(\exp(tDX)=\exp(tX)\) for
all \(t\), so the derivatives agree. In the second case \(v(t)=\exp(tDX)=\sigma(\exp(tX))\)
satisfies \(v(t)\,s(u(t))=1\) with \(u(t)=\exp(tX)\); the product rule at \(t=0\), where
\(u(0)=v(0)=1\), gives \(DX+s(X)=0\).

`exists_ambient_of_isIdOrInvolutionInverse` collects the consequences: \(D\) is the restriction
of a linear map \(f\) of \(\mathbb A\) (\(f=1\), respectively \(f=-s\)) with
\(f(a^\dagger)=f(a)^\dagger\), \(f\circ f=1\), \(f(ab-ba)=f(a)f(b)-f(b)f(a)\) and
\(f(uau^{-1})=\sigma(u)f(a)\sigma(u)^{-1}\) for \(u\) in the image of \(G\), and moreover
\(\sigma\circ\sigma=1\). For \(f=-s\): \(-s(-s(a))=a\), \(-s(ab-ba)=s(a)s(b)-s(b)s(a)\), and
\(-s(uau^{-1})=s(u)^{-1}(-s(a))s(u)\) with \(\sigma(u)=s(u)^{-1}\); \(\sigma(\sigma(g))\) and \(g\)
have the same image in \(\mathbb A^\times\), and that map is injective (`toUnits_injective`).

## Consequences for \(D\)

Under `IsIdOrInvolutionInverse` and \(\sigma(\exp X)=\exp(DX)\):

- `apply_apply_of_isIdOrInvolutionInverse`: \(\sigma(\sigma(g))=g\).
- `diff_diff`: \(D(DX)=X\); `diff_lie`: \(D[X,Y]=[DX,DY]\); `diffLieEquiv` is \(D\) as a Lie
  algebra automorphism of \(\mathfrak g\).
- `diff_mem_realKAlgebra`, `diff_mem_pSpace`: \(D\) preserves \(\mathfrak k\)
  (\(X^\dagger=-X\)) and \(\mathfrak p\) (\(X^\dagger=X\)), because \(f\) commutes with \(\dagger\).
- `diff_adjoint`: \(D(\operatorname{Ad}(g)X)=\operatorname{Ad}(\sigma g)(DX)\).
- `diffP` is the restriction of \(D\) to \(\mathfrak p\). `projectionOnto_comp_diff`: the
  projection of \(\mathfrak g\) onto \(\mathfrak p\) along \(\mathfrak k\) commutes with \(D\)
  (write \(X=p+k\) and use that \(D\) preserves both summands); `diff_comp_subtype`: the
  inclusion of \(\mathfrak p\) intertwines `diffP` with \(D\).
- Complexified, with \(D_{\mathbb C}\) the base change of \(D\) to
  \(\mathfrak g_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\mathfrak g\):
  `complexPProjection_comp_diff` and `diff_comp_complexPInclusion` (the same two facts for the
  projection \(P\colon\mathfrak g_{\mathbb C}\to\mathfrak p_{\mathbb C}\) and the inclusion
  \(\iota\colon\mathfrak p_{\mathbb C}\to\mathfrak g_{\mathbb C}\)),
  `baseChange_diff_comp_self` (\(D_{\mathbb C}^2=1\)), `baseChange_diff_lie` (\(D_{\mathbb C}\)
  respects the bracket, by the Library lemma `baseChange_lie`), and
  `baseChange_diff_comp_complexAdjoint`
  (\(D_{\mathbb C}\circ\operatorname{Ad}(g)=\operatorname{Ad}(\sigma g)\circ D_{\mathbb C}\),
  checked on pure tensors).

## Determinants

`det_one_sub_comp_comm` is Sylvester's determinant identity for linear maps
\(f\colon V\to W\), \(g\colon W\to V\) between finite-dimensional vector spaces:
\(\det(1-gf)=\det(1-fg)\), from Mathlib's matrix version `Matrix.det_one_sub_mul_comm` in bases.

`det_one_sub_diff_comp_projection`: for every linear map \(A\) of \(\mathfrak g_{\mathbb C}\),
\[
\det\big(1-D_{\mathbb C}A\,\iota P\mid\mathfrak g_{\mathbb C}\big)
=\det\big(1-P A D_{\mathbb C}\iota\mid\mathfrak p_{\mathbb C}\big).
\]
With \(D_{\mathfrak p}\) the complexified restriction:
\(\det(1-(D_{\mathbb C}A\iota)P)=\det(1-P D_{\mathbb C}A\iota)\) (Sylvester)
\(=\det(1-D_{\mathfrak p}(PA\iota))\) (\(PD_{\mathbb C}=D_{\mathfrak p}P\))
\(=\det(1-(PA\iota)D_{\mathfrak p})\) (Sylvester)
\(=\det(1-PAD_{\mathbb C}\iota)\) (\(\iota D_{\mathfrak p}=D_{\mathbb C}\iota\)).
For \(A=\operatorname{Ad}(k^{-1})\) the right side is the determinant in
`Langlands.RealReductive.RealReductiveGroup.lefschetzDensity` with \(L=D_{\mathbb C}\).
