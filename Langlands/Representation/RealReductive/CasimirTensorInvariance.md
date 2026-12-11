# Invariance of the Casimir tensor

Let \(B\) be a symmetric bilinear form on a module \(M\) over a commutative ring \(\Bbbk\), and
\(e\) a basis of \(M\) with \(B(e_a,e_b)=s_a\delta_{ab}\) and \(s_a^2=1\). The tensor
\(\sum_a s_a\,e_a\otimes e_a\) is the inverse of \(B\). This module shows that it is invariant
under linear maps preserving \(B\) and annihilated by \(B\)-skew linear maps acting as
derivations. It then applies these facts to a Casimir form of a real reductive group, as needed for the
Casimir element \(\Omega=\sum_a s_aY_a^2\) (`casimir`) in the Lefschetz relation
`Langlands.RealReductive.EulerPoincareCasimirCommutatorStatement`. The invariance is stated
through an arbitrary bilinear map \(\Phi\), so that the same lemma serves for the tensor itself
(\(\Phi=\otimes\)) and for operators of the form \(\sum_a s_a\,\beta(e_a)\,\iota(e_a)\).

## The algebraic statements (namespace `Langlands.CasimirTensor`)

Hypotheses: `hB : ∀ a b, B (e a) (e b) = if a = b then s a else 0`, `hs : ∀ a, s a * s a = 1`,
and, where needed, symmetry `hsymm : ∀ u v, B u v = B v u`.

- `sum_smul_form_smul`: \(x=\sum_a s_a B(x,e_a)\,e_a\). The linear map
  \(x\mapsto\sum_a s_aB(x,e_a)e_a\) agrees with the identity on the basis \(e\).
- `bilin_eq_sum`: for every bilinear map \(\Phi\colon M\times M\to P\),
  \(\Phi(u,v)=\sum_{b,c}s_bB(u,e_b)\,s_cB(v,e_c)\,\Phi(e_b,e_c)\), by expanding \(u\) and \(v\).
- `sum_smul_bilin_map`: if \(\varphi\) preserves \(B\) and has a right inverse \(\psi\), then
  \(\sum_a s_a\Phi(\varphi e_a,\varphi e_a)=\sum_a s_a\Phi(e_a,e_a)\). Proof: by `bilin_eq_sum`
  the left side is \(\sum_{b,c}s_bs_c\,g_{bc}\,\Phi(e_b,e_c)\) with
  \(g_{bc}=\sum_a s_aB(\varphi e_a,e_b)B(\varphi e_a,e_c)\). Since
  \(B(\varphi e_a,x)=B(\psi x,e_a)\), the expansion of \(\psi e_b\) gives
  \(g_{bc}=B(\psi e_b,\psi e_c)=B(e_b,e_c)=s_b\delta_{bc}\), and \(s_b^3=s_b\).
- `sum_smul_bilin_derivation`: if \(B(Au,v)+B(u,Av)=0\) for all \(u,v\), then
  \(\sum_a s_a\big(\Phi(Ae_a,e_a)+\Phi(e_a,Ae_a)\big)=0\). Proof: expanding \(Ae_a\) gives
  \(\sum_{a,b}s_as_b\big(B(Ae_a,e_b)+B(Ae_b,e_a)\big)\Phi(e_b,e_a)\), and each coefficient
  vanishes by skewness and symmetry.

## The Casimir form of a real reductive group (namespace `Langlands.RealReductive.RealReductiveGroup`)

Let \(B\) be a `CasimirForm` (an \(\operatorname{Ad}(G)\)-invariant symmetric form on
\(\mathfrak g\)), \(B_{\mathbb C}\) = `B.form.baseChange ℂ` its complex bilinear extension to
\(\mathfrak g_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\mathfrak g\), and \(Y\) a basis of
\(\mathfrak g\) adapted to \(B\) with signs \(s'\) (`CasimirForm.IsAdaptedBasis`).

- `CasimirForm.form_lie_add_form_lie`: \(B([X,U],V)+B(U,[X,V])=0\). The function
  \(t\mapsto B(\operatorname{Ad}(\exp tX)U,\operatorname{Ad}(\exp tX)V)\) is constant by
  `adjoint_invariant`; its derivative at \(0\), computed with the Library lemma
  `hasDerivAt_adjoint_exp_smul_apply` and the product rule for the continuous bilinear map
  \(B\), is the left side.
- `CasimirForm.baseChange_symm`, `CasimirForm.baseChange_lie_add_lie`,
  `CasimirForm.baseChange_map_map`: \(B_{\mathbb C}\) is symmetric, infinitesimally invariant
  under \(\mathfrak g_{\mathbb C}\), and preserved by \(f_{\mathbb C}\) whenever the real linear map
  \(f\) preserves \(B\) (induction on tensors, using
  \([a\otimes X,b\otimes U]=ab\otimes[X,U]\)).
- `CasimirForm.IsAdaptedBasis.baseChange`, `CasimirForm.IsAdaptedBasis.complex_sign_mul_self`:
  the basis \(1\otimes Y_a\) of \(\mathfrak g_{\mathbb C}\) is adapted to \(B_{\mathbb C}\) with
  the same signs.
- `CasimirForm.IsAdaptedBasis.sum_lie_tmul_add`: for \(x\in\mathfrak g_{\mathbb C}\),
  \(\sum_a\big([x,s'_a(1\otimes Y_a)]\otimes(1\otimes Y_a)+s'_a(1\otimes Y_a)\otimes
  [x,1\otimes Y_a]\big)=0\) in \(\mathfrak g_{\mathbb C}\otimes_{\mathbb C}\mathfrak g_{\mathbb C}\):
  `sum_smul_bilin_derivation` with \(A=\operatorname{ad}x\) and \(\Phi=\otimes\).
- `sum_smul_tmul_symm`: the tensor \(\sum_a s'_a(1\otimes Y_a)\otimes(1\otimes Y_a)\) is
  symmetric.
- `CasimirForm.IsAdaptedBasis.sum_smul_bilin_map`: if the real linear map \(f\) preserves \(B\)
  and has a right inverse, then
  \(\sum_a s'_a\Phi(1\otimes fY_a,1\otimes fY_a)=\sum_a s'_a\Phi(1\otimes Y_a,1\otimes Y_a)\)
  for every complex bilinear map \(\Phi\) on \(\mathfrak g_{\mathbb C}\).
- `CasimirForm.IsAdaptedBasis.sum_smul_bilin_complexAdjoint`: the case
  \(f=\operatorname{Ad}(g)\), with right inverse \(\operatorname{Ad}(g^{-1})\).
