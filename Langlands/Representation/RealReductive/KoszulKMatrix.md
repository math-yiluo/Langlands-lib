# The matrix of \(K\) on \(W\otimes\Lambda\mathfrak g_{\mathbb C}^*\) and the Lefschetz supertrace

This module, namespace `Langlands.RealReductive.RealReductiveGroup`, collects the
finite-dimensional linear algebra and the facts about a finite-dimensional representation \(F\)
that enter the Koszul-type complex \(W\otimes\Lambda\mathfrak g_{\mathbb C}^*\) used for the
Lefschetz relation `Langlands.RealReductive.EulerPoincareCasimirCommutatorStatement`
(\(W\) the Harish-Chandra module of \(F\), \(\mathfrak g_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\mathfrak g\)
= `R.complexLieAlgebra`). The file contains no statement of that relation. Its contents are:

1. the representation \(g\mapsto\Lambda(\operatorname{Ad}(g)^{-*})\) of \(G\) on
   \(\Lambda\mathfrak g_{\mathbb C}^*\) (`DualExterior`), the continuity of its coefficients and
   its derivative along one-parameter subgroups;
2. the matrix \(E(k)\) of \(\rho(k)\otimes\Lambda(\operatorname{Ad}(k)^{-*})\) in a tensor
   product basis, with continuity and derivative of its entries;
3. its compatibility with the twist \(\Theta=\theta_W\otimes\Lambda(D_{\mathbb C}^*)\) by an
   automorphism \(\sigma\) of differential \(D\);
4. for finite-dimensional \(F\): the operators of \(F\) on its Harish-Chandra space and the
   computation of the supertrace \(\operatorname{tr}\big((\rho_F(k)\theta_F)\otimes
   (\gamma\,\Lambda(Q^*)\,\Lambda(\operatorname{Ad}(k)^{-*})\,\Lambda(D_{\mathbb C}^*))\big)\) as the
   Lefschetz density `lefschetzDensity`.

The exterior algebra conventions (`DualExterior`, `transposeMap`, `gradeInv`, `extMul`,
`contr`) are those of `Langlands.Algebra.DualExteriorCAR`; `lam` is the operator
\(\lambda(x)=\sum_k\varepsilon(e^k)\,\iota([e_k,x])\) of `Langlands.Algebra.CliffordWignerIdentity`,
the derivation of \(\Lambda L^*\) extending \(\varphi\mapsto-\varphi\circ\operatorname{ad}x\).
The use of \(\Lambda\mathfrak g_{\mathbb C}^*\) with the contragredient adjoint action is the
standard Chevalley–Eilenberg (Koszul) complex of relative Lie algebra cohomology, as in
Borel–Wallach, *Continuous cohomology, discrete subgroups, and representations of reductive
groups*, Chapter I.

## Finite-dimensionality of \(\Lambda V\)

`Langlands.CliffordWigner.finiteDimensional_exteriorAlgebra` (an instance): the exterior algebra
of a finite-dimensional complex vector space is finite-dimensional, from Mathlib's basis
`Module.Basis.ExteriorAlgebra` indexed by the finite subsets of a basis of \(V\).

## The representation of \(G\) on \(\Lambda\mathfrak g_{\mathbb C}^*\)

- `complexAdjoint_symm_apply`: \(\operatorname{Ad}(g)^{-1}=\operatorname{Ad}(g^{-1})\) on
  \(\mathfrak g_{\mathbb C}\).
- `dualExteriorMap_complexAdjoint`: \(\Lambda(\operatorname{Ad}(g)^{-*})=\Lambda(\operatorname{Ad}(g^{-1})^*)\),
  i.e. `dualExteriorMap` of \(\operatorname{Ad}(g)\) is `transposeMap` of \(\operatorname{Ad}(g^{-1})\).
- `dualExteriorAdjoint : Representation ℂ G (DualExterior R.complexLieAlgebra)`,
  \(g\mapsto\Lambda(\operatorname{Ad}(g)^{-*})\): a linear form \(\varphi\) goes to
  \(\varphi\circ\operatorname{Ad}(g)^{-1}\), extended to the exterior algebra as an algebra
  automorphism. Multiplicativity is `transposeMap_comp` with
  \(\operatorname{Ad}((gh)^{-1})=\operatorname{Ad}(h^{-1})\operatorname{Ad}(g^{-1})\).
  `dualExteriorAdjoint_apply` (definitional) and `dualExteriorAdjoint_eq_transposeMap` restate it.
- `continuous_dualExteriorAdjoint_coefficient`: every coefficient
  \(g\mapsto\ell(\Lambda(\operatorname{Ad}(g)^{-*})\omega)\) is continuous. Proof by induction on
  \(\omega\) (`CliffordAlgebra.left_induction`, for all \(\ell\) at once): on \(\varphi\wedge\omega\),
  expand \(\varphi\circ\operatorname{Ad}(g)^{-1}=\sum_i\varphi(\operatorname{Ad}(g^{-1})b_i)\,b^i\)
  in a basis \(b\) and its dual basis; the coefficients \(g\mapsto\varphi(\operatorname{Ad}(g^{-1})b_i)\)
  are continuous by `continuous_apply_complexAdjoint`, and \(\omega\mapsto\ell(b^i\wedge\omega)\) is
  another linear form, covered by the induction hypothesis.
- `hasDerivAt_complexAdjoint_exp_smul_coefficient`: \(t\mapsto\varphi(\operatorname{Ad}(\exp tZ)y)\)
  has derivative \(\varphi([1\otimes Z,y])\) at \(0\), for \(Z\in\mathfrak g\). Proof: in a basis,
  the matrix of \(\operatorname{Ad}(\exp tZ)\) is \(\exp(t\,\operatorname{ad}(1\otimes Z))\)
  (`complexAdjointUnits_exp`, `toMatrix_expAd`), whose derivative at \(0\) is the matrix of
  \(\operatorname{ad}(1\otimes Z)\) (`hasDerivAt_exp_smul_const'`); compose with the linear
  functional \(M\mapsto\varphi(My)\).
- `hasDerivAt_dualExteriorAdjoint_exp_coefficient`: \(t\mapsto\ell(\Lambda(\operatorname{Ad}(\exp tZ)^{-*})\omega)\)
  has derivative \(\ell(\lambda(1\otimes Z)\omega)\) at \(0\), for any basis \(e\) defining
  \(\lambda\). Proof: \(\Lambda(\operatorname{Ad}(\exp tZ)^{-*})=\Lambda(h_t^*)\) with
  \(h_t=\operatorname{Ad}(\exp(-tZ))\), \(h_0=1\) and \(\varphi(h_t y)\) of derivative
  \(-\varphi([1\otimes Z,y])\) (the previous item composed with \(t\mapsto-t\)); then
  `hasDerivAt_transposeMap` of `Langlands.Archimedean.ExteriorAlgebraMapDerivative`.

## The matrix \(E(k)\)

Let \(\rho\) be a representation of \(K\) (`R.maximalCompact`) on \(W\), \(b_W\) a finite basis of
\(W\) and \(b_\Lambda\) a finite basis of \(\Lambda\mathfrak g_{\mathbb C}^*\).

- `koszulKMatrix ρ bW bΛ : R.maximalCompact →* Matrix (ιW × ιΛ) (ιW × ιΛ) ℂ` is
  \(k\mapsto E(k)\), the matrix of \(\rho(k)\otimes\Lambda(\operatorname{Ad}(k)^{-*})\) in the
  tensor product basis \(b_W\otimes b_\Lambda\): the tensor product representation
  (`Representation.tprod`) followed by `LinearMap.toMatrixAlgEquiv`.
  `koszulKMatrix_eq_toMatrix` writes it as `LinearMap.toMatrix` of `TensorProduct.map`;
  `koszulKMatrix_apply` gives the entries
  \(E(k)_{(a,\alpha),(b,\beta)}=b_W^a(\rho(k)b_{W,b})\cdot b_\Lambda^\alpha(\Lambda(\operatorname{Ad}(k)^{-*})b_{\Lambda,\beta})\)
  (`TensorProduct.toMatrix_map`, a Kronecker product).
- `continuous_koszulKMatrix_apply`: the entries are continuous on \(K\) when the coefficients of
  \(\rho\) are (product of continuous coefficients, using the continuity above).
- `toMatrix_rTensor_add_lTensor_apply`: the entries of the matrix of \(A\otimes1+1\otimes B\) in a
  tensor product basis are \(b_W^a(Ab_{W,b})\,\delta_{\alpha\beta}+\delta_{ab}\,b_\Lambda^\alpha(Bb_{\Lambda,\beta})\).
- `hasDerivAt_koszulKMatrix_apply`: if \(t\mapsto\exp(tZ)\) stays in \(K\) and the coefficients of
  \(t\mapsto\rho(\exp tZ)\) have derivative given by \(A\in\operatorname{End}W\) at \(0\), then each
  entry of \(t\mapsto E(\exp tZ)\) has derivative at \(0\) the corresponding entry of the matrix of
  \(A\otimes1+1\otimes\lambda(1\otimes Z)\). Proof: product rule for the two factors of
  `koszulKMatrix_apply`, whose values at \(t=0\) are Kronecker deltas.
- `continuous_koszulKMatrix_apply_of_isGKModule` and
  `hasDerivAt_koszulKMatrix_apply_of_isGKModule`: the same for a \((\mathfrak g_{\mathbb C},K)\)-module
  \((\rho,\pi)\) (`R.IsGKModule ρ π`) and \(Z\in\mathfrak k_0\) (`R.realKAlgebra`), along the
  one-parameter subgroup `R.maximalCompactOneParameter`, with \(A=\pi(1\otimes Z)\). They are the
  continuity clause and the tangent-curve clause of `IsGKModule`, the latter applied to the tangent
  curve of `isPairTangent_maximalCompactOneParameter`.

## The twist by \(\sigma\)

Let \(\sigma\) be a smooth automorphism of \(G\) preserving \(K\) which is the identity or
\(g\mapsto s(g)^{-1}\) (`IsIdOrInvolutionInverse`), with differential \(D\)
(\(\sigma(\exp X)=\exp(DX)\)), and \(D_{\mathbb C}\) = `D.baseChange ℂ`.

- `transposeMap_diff_mul_dualExteriorAdjoint`:
  \(\Lambda(D_{\mathbb C}^*)\,\Lambda(\operatorname{Ad}(g)^{-*})=\Lambda(\operatorname{Ad}(\sigma g)^{-*})\,\Lambda(D_{\mathbb C}^*)\).
  Proof: by `transposeMap_comp` this is \(\operatorname{Ad}(g^{-1})D_{\mathbb C}=D_{\mathbb C}\operatorname{Ad}((\sigma g)^{-1})\),
  which is `baseChange_diff_comp_complexAdjoint` at \(\sigma(g^{-1})\) together with
  \(\sigma^2=1\) (`apply_apply_of_isIdOrInvolutionInverse`).
- `transposeMap_diff_mul_self`: \(\Lambda(D_{\mathbb C}^*)^2=1\), from \(D_{\mathbb C}^2=1\)
  (`baseChange_diff_comp_self`).
- `toMatrix_map_mul_koszulKMatrix`: if \(\theta_W\in\operatorname{End}W\) satisfies
  \(\theta_W\rho(k)=\rho(\sigma k)\theta_W\) for all \(k\), then the matrix \(\Theta\) of
  \(\theta_W\otimes\Lambda(D_{\mathbb C}^*)\) satisfies \(\Theta\,E(k)=E(\sigma k)\,\Theta\)
  (\(\sigma k\) = `σ.kRestrict k`). Proof: the identity of linear maps from the two intertwining
  relations and `TensorProduct.map_mul`, then `LinearMap.toMatrix_mul`.

## Finite-dimensional \(F\)

Let \(F\) be a Hilbert representation of \(G\) with \(F.\mathrm{Space}\) finite-dimensional. Its
Harish-Chandra space is all of \(F.\mathrm{Space}\) (`harishChandraSpace_eq_top_of_finiteDimensional`).

- `harishChandraRestrict F T`: an operator \(T\) of \(F.\mathrm{Space}\) restricted to the
  Harish-Chandra space; `coe_harishChandraRestrict_apply`, `harishChandraRestrict_mul`
  (multiplicative), `trace_harishChandraRestrict` (same trace, `LinearMap.trace_restrict_eq_of_forall_mem`).

Let \((\rho_F,dF)\) be the Harish-Chandra module of \(F\) (`IsHarishChandraModuleOf`) and
\(\theta_F\) a continuous operator of \(F\) with \(\theta_F F(g)=F(\sigma g)\theta_F\); write
\(\theta_W\) for its restriction.

- `eq_harishChandraRestrict_of_isHarishChandraModuleOf`: \(\rho_F(k)\) is the restriction of \(F(k)\).
- `hasLieDerivativeFrechet_diff`: \(\theta_F\) maps a derivative of \(F\) along \(X\) at \(v\) to the
  derivative along \(DX\) at \(\theta_F v\): apply the continuous map \(\theta_F\) to the difference
  quotients \(t^{-1}(F(\exp tX)v-v)\) and use \(\theta_F F(\exp tX)=F(\exp tDX)\theta_F\).
- `harishChandraRestrict_mul_dF`: \(\theta_W\,dF(x)=dF(D_{\mathbb C}x)\,\theta_W\) for
  \(x\in\mathfrak g_{\mathbb C}\). On \(x=1\otimes X\), \(dF(x)\) is the Lie derivative of \(F\)
  along \(X\) (second clause of `IsHarishChandraModuleOf`), so this is the previous item; general
  \(x\) by \(\mathbb C\)-linearity.
- `harishChandraRestrict_mul_ρF`: \(\theta_W\rho_F(k)=\rho_F(\sigma k)\theta_W\).
- `harishChandraRestrict_mul_self`: \(\theta_W^2=1\) when \(\theta_F^2=1\).
- `trace_ρF_mul_harishChandraRestrict`: \(\operatorname{tr}(\rho_F(k)\theta_W)=\operatorname{tr}(\theta_F F(k))\).
- `trace_map_eq_lefschetzDensity`: with \(Q=\iota_{\mathfrak p}\circ P_{\mathfrak p}\) the projection
  of \(\mathfrak g_{\mathbb C}\) onto \(\mathfrak p_{\mathbb C}\) along \(\mathfrak k_{\mathbb C}\)
  (`complexPInclusion`, `complexPProjection`) and \(\gamma\) the grade involution,
  \[
  \operatorname{tr}\Big((\rho_F(k)\theta_W)\otimes\big(\gamma\,\Lambda(Q^*)\,\Lambda(\operatorname{Ad}(k)^{-*})\,\Lambda(D_{\mathbb C}^*)\big)\Big)
  =\operatorname{tr}(\theta_F F(k))\,\det\big(1-P_{\mathfrak p}\operatorname{Ad}(k^{-1})D_{\mathbb C}\iota_{\mathfrak p}\big|\mathfrak p_{\mathbb C}\big),
  \]
  which is `R.lefschetzDensity F θF (D.baseChange ℂ) k`. Proof: the trace of a tensor product of
  maps is the product of traces (`LinearMap.trace_tensorProduct'`); the first factor is the
  previous item; in the second, \(\Lambda(\operatorname{Ad}(k^{-1})^*)\Lambda(D_{\mathbb C}^*)=\Lambda(h^*)\) with
  \(h=D_{\mathbb C}\operatorname{Ad}(k^{-1})\), and
  \(\operatorname{tr}(\gamma\Lambda(Q^*)\Lambda(h^*))=\det(1-hQ)\) (`trace_gradeInv_mul_transposeMap`
  of `Langlands.Algebra.DualExteriorTrace`); finally
  \(\det(1-D_{\mathbb C}\operatorname{Ad}(k^{-1})\,\iota_{\mathfrak p}P_{\mathfrak p})=\det(1-P_{\mathfrak p}\operatorname{Ad}(k^{-1})D_{\mathbb C}\iota_{\mathfrak p})\)
  is `det_one_sub_diff_comp_projection`.
