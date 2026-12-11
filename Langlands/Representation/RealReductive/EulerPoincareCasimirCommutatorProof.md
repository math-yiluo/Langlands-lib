# Proof of the Casimir relation for the Lefschetz measure

This module, `Langlands.Representation.RealReductive.EulerPoincareCasimirCommutatorProof`, proves
`Langlands.RealReductive.EulerPoincareCasimirCommutatorStatement` by the theorem
`Langlands.RealReductive.eulerPoincareCasimirCommutator` (universes `u v w`, the statement's
hypotheses unchanged). Under those hypotheses it produces \(a,b\in R(\mathfrak g,K)\) =
`R.kFiniteDistributionAlgebra` with \(a=\) `R.densityOperator (R.lefschetzDensity F θF (D.baseChange ℂ))`,
\(b=\) `R.envelopingTestAction (R.casimir Y s') * a` and
\(b-w\,a\in\) `twistedCommutatorSubgroup R.kFiniteDistributionAlgebra σ.distributionTransport`.

The hypotheses \(B(DX,DY)=B(X,Y)\) and \(\Omega=\) `R.casimir Y s'` \(\in\) `R.envelopingCenter` are not
used. The proof does not use the exactness of the relative Koszul resolution
\(R(\mathfrak g,K)\otimes_{R(K)}(\Lambda^\bullet\mathfrak p\otimes W)\to W\), and neither this module nor the
modules it imports state that exactness: the argument works with the operator form of the Koszul
complex and Wigner's homotopy directly.

## Sources

The relation is derived in the Markdown of `EulerPoincareCasimirCommutatorStatement`, which also
gives its relation to the printed arguments of L. Clozel, Publ. Math. IHÉS 73 (1991),
pp. 114–115, and J.-P. Labesse, Math. Ann. 291 (1991), p. 616 (Proposition 12), where the
vanishing of \((\mathfrak g,K)\)-cohomology is proved with the Koszul complex and Wigner's lemma
(A. Borel and N. Wallach, *Continuous cohomology, discrete subgroups, and representations of
reductive groups*, 2nd ed. (2000), Theorem I.4.1). The implemented proof is a direct matrix
computation; no printed source carries it out in this form.

## The argument

Let \(W\) be the Harish-Chandra space of the finite-dimensional representation \(F\) (a subspace
of \(F\), hence finite-dimensional), with the representation
\(\rho=\rho_F\) of \(K\), the action \(\pi=d_F\) of \(\mathfrak g_{\mathbb C}\) (a \((\mathfrak g_{\mathbb C},K)\)-module,
`IsGKModule`), and \(\theta_W\) the restriction of \(\theta_F\) (`harishChandraRestrict`). Choose bases
\(b_W\) of \(W\) and \(b_\Lambda\) of \(\Lambda\mathfrak g_{\mathbb C}^*\) and work with square matrices over
\(\mathcal A=\) `Module.End ℂ R.smoothTestFunctions` indexed by \(\iota_W\times\iota_\Lambda\)
(`Langlands.Representation.RealReductive.KoszulCasimirComplex`). The objects are

- \(d\) = `koszulD`, \(H\) = `koszulH`, with \(dH+Hd=\operatorname{diag}(\Omega)-w\)
  (`koszulD_mul_koszulH_add`);
- \(P_K\) = `kMatrixDensity (koszulKMatrix ρ bW bΛ)`, the matrix of operators of the measures
  \(E(k)_{\alpha\beta}\,dk\), \(E(k)\) the matrix of \(\rho(k)\otimes\Lambda(\operatorname{Ad}(k)^{-*})\)
  (`Langlands.Representation.RealReductive.KoszulKMatrix`,
  `Langlands.Representation.RealReductive.KFiniteDensityOperatorCalculus`);
- \(J=1\otimes\Lambda(Q^*)\), \(Q\) the projection of \(\mathfrak g_{\mathbb C}\) onto \(\mathfrak p_{\mathbb C}\) along
  \(\mathfrak k_{\mathbb C}\), and \(P=JP_K\);
- \(\Gamma=1\otimes\gamma\), \(\gamma\) the grade involution (`gradeInv`), and
  \(\Theta=\theta_W\otimes\Lambda(D_{\mathbb C}^*)\).

The proof establishes the hypotheses of `casimir_supertrace_eq` for the ring involution
\(\sigma_*\) of \(\mathcal A\) (`SmoothKAutomorphism.transport`; `transport_transport` shows
\(\sigma_*^2=1\) from `apply_apply_of_isIdOrInvolutionInverse`), shows that all the matrix entries
involved lie in \(R(\mathfrak g,K)\), and identifies \(\tau=\sum_i(\Gamma P\Theta)_{ii}\) with the operator
of the Lefschetz measure.

### Generic identities (namespace `Langlands.CliffordWigner`)

In an algebra \(A\) with operators \(\varepsilon\), \(\iota\):

- naturality of the homotopy `mul_hOp`, `mul_koszulHOp`, and of the differential `mul_koszulDOp`
  (via `mul_dOp` of `CliffordWignerIdentity`); `mul_koszulDOp_eq_map`: if an algebra map \(f\)
  fixes the \(\varepsilon\)'s and \(\iota\)'s and \(\Theta\,(T,M)(x)=f((T,M)(Bx))\,\Theta\) for an
  involutive Lie automorphism \(B\), then \(\Theta d=f(d)\Theta\);
- `mul_koszulDOp_eq_neg` and `map_mul_koszulDOp_eq_neg`: an element anticommuting with the
  \(\varepsilon\)'s and \(\iota\)'s and commuting with \(T\), \(M\) anticommutes with \(d\);
- basic elements: for the product \(J_0=\prod_{z\in zs}\iota(e_z)\varepsilon(e^z)\) (`basicProj` of
  `CliffordWignerIdentity`), `basicProj_mul_koszulDOp_mul` says \(J_0\) fixes \(dY\) when
  \(\iota(e_z)Y=0\) and \((T+M+\lambda)(e_z)Y=0\) for \(z\in zs\); `basicProj_mul_koszulHOp_mul` says
  \(J_0\) fixes \(HY\) when \(\iota(e_z)Y=0\) (from Cartan's formula `con_mul_dOp_add` and
  `basicProj_mul_of_con_mul`);
- membership: \(d\) and \(H\) lie in any subalgebra containing their ingredients
  (`koszulDOp_mem`, `koszulHOp_mem`, and the versions `koszulDOp_mem_of`, `koszulHOp_mem_of` for a
  predicate closed under the algebra operations, through `subalgebraOf`);
- small product identities (`mul3_of_left`, `mul2_of_right`, `mul_mul_of_basic`, …);
- `exists_twistedCommutator_of_eq`: in a non-unital subalgebra \(S\) with an endomorphism
  \(\theta\), an identity \(t\tau-w\tau=-\sum_{i,j}(\theta(u_{ij})v_{ji}-v_{ji}u_{ij})\) with
  \(\tau,u_{ij},v_{ij}\in S\) gives \(a=\tau\), \(b=t\tau\in S\) with \(b-wa\) in
  `twistedCommutatorSubgroup S θ`.

### The projection \(Q\) and the \(K\)-average

- `pProjection_comp_of_mapsTo`, `complexPProjection_comp_baseChange`: \(Q\) commutes with the
  complexification of every real linear map preserving \(\mathfrak k_0\) and \(\mathfrak p\);
  `complexPProjection_comp_complexAdjoint`: \(Q\) commutes with \(\operatorname{Ad}(k)\), \(k\in K\)
  (`maximalCompactAdjoint_mem_realKAlgebra`, `maximalCompactAdjoint_mem_pSpace`).
- `exists_kpBasis`: a basis \(e\) of \(\mathfrak g_{\mathbb C}\) and a list \(zs\) with \(e_z=1\otimes Z\),
  \(Z\in\mathfrak k_0\), for \(z\in zs\) and \(Q e_j=0\) or \(e_j\) according as \(j\in zs\) or not (the
  complexification of a basis adapted to \(\mathfrak g=\mathfrak k_0\oplus\mathfrak p\)).

### \(K\)-equivariance and the identities for \(P\)

- `kMatrixTranslate_mul_koszulD`, `kMatrixTranslate_mul_koszulH`: \(E(k)R_k\) commutes with \(d\)
  and \(H\) (\(R_k\) right translation); they follow from the transformation rules of
  \(\varepsilon\), \(\iota\), the diagonal action (`rightTranslateTest_mul_envelopingTestAction_ι`) and
  \(1\otimes\pi\) (`rep_mul_of_isGKModule`), with the \(\operatorname{Ad}(G)\)-invariance of the Casimir
  tensor (`CasimirForm.IsAdaptedBasis.sum_smul_bilin_complexAdjoint`) for \(H\).
  `kMatrixTranslate_mul_koszulExterior_transposeMap`: \(E(k)R_k\) commutes with \(J\), hence
  \(JP_K=P_KJ\) (`koszulExterior_transposeMap_mul_kMatrixDensity`).
- `basicProj_koszul_eq`: \(J=\prod_{z\in zs}\iota(e_z)\varepsilon(e^z)\); so \(\iota(e_z)J=0\) for
  \(z\in zs\) (`koszulContr_mul_koszulExterior_transposeMap`).
- `koszul_add_lam_mul_kMatrixDensity` (**infinitesimal \(K\)-invariance**):
  \((Z\otimes1+1\otimes\pi(Z)+\lambda(Z))P_K=0\) for \(Z\in\mathfrak k_0\), from
  `envelopingTestAction_add_mul_kMatrixDensity` and the derivative of \(E\) along \(\exp(tZ)\)
  (`hasDerivAt_koszulKMatrix_apply_of_isGKModule`).
- `basic_mul_koszulD_mul` (\(PdP=dP\)): \(P_K\,(dJP_K)=dJP_K\) by `kMatrixDensity_mul_mul_kMatrixDensity`
  and the \(K\)-equivariance of \(dJ\); and \(J\) fixes \(dJP_K\) by `basicProj_mul_koszulDOp_mul`,
  since \(\iota(e_z)JP_K=0\) and \((\alpha+\lambda)(e_z)JP_K=(\alpha+\lambda)(e_z)P_KJ=0\).
  `basic_mul_koszulH_mul` (\(PHP=HP\)) in the same way.
- `koszulExterior_gradeInv_mul_koszulD` (\(\Gamma d=-d\Gamma\)), from `map_mul_koszulDOp_eq_neg`
  and the anticommutation of \(\gamma\) with exterior multiplication and contraction;
  `koszulExterior_gradeInv_mul_basic` (\(\Gamma P=P\Gamma\)).

### The twist

- `mapMatrix_transport_testScalar`: \(\sigma_*\) fixes scalar matrices;
  `mapMatrix_transport_testDiagonal`: \(\sigma_*\operatorname{diag}(x)=\operatorname{diag}(D_{\mathbb C}x)\)
  (`SmoothKAutomorphism.transport_envelopingTestAction_ι`).
- `twist_mul_self` (\(\Theta^2=1\)) from \(\theta_W^2=1\) and \(\Lambda(D_{\mathbb C}^*)^2=1\)
  (`transposeMap_diff_mul_self`); `twist_mul_koszulD` (\(\Theta d=\sigma_*(d)\Theta\)) by
  `mul_koszulDOp_eq_map` with \(B=D_{\mathbb C}\), using \(\theta_W\pi(x)=\pi(D_{\mathbb C}x)\theta_W\)
  (`harishChandraRestrict_mul_dF`); `twist_mul_basic` (\(\Theta P=\sigma_*(P)\Theta\)) by
  `map_transport_kMatrixDensity`, `toMatrix_map_mul_koszulKMatrix`
  (\(\Theta_0E(k)=E(\sigma k)\Theta_0\)) and the commutation of \(Q\) with \(D_{\mathbb C}\)
  (`complexPProjection_comp_diff`, `diff_comp_complexPInclusion`).
- `twist_eq`: \(\Theta\) is the scalar matrix of \(\theta_W\otimes\Lambda(D_{\mathbb C}^*)\).

### Membership and the supertrace

- The matrices \(d\), \(H\), \(J\), \(\Gamma\) and scalar matrices have entries in the image of
  \(U(\mathfrak g_{\mathbb C})\) (`koszulD_mem_range`, `koszulH_mem_range`, …), so the entries of
  \(dP\), of \(\Gamma HP\Theta\) and the trace \(\tau\) lie in \(R(\mathfrak g,K)\)
  (`koszulD_entry_mem`, `koszulH_entry_mem`, `sum_supertrace_mem`, through `mul_kMatrixDensity_mem`).
- `sum_supertrace_eq_densityOperator`: \(\tau\) is the operator of the measure
  \(h(k)\,dk\) with \(h(k)=\operatorname{tr}\big((\rho(k)\theta_W)\otimes(\gamma\Lambda(Q^*)\Lambda(\operatorname{Ad}(k)^{-*})\Lambda(D_{\mathbb C}^*))\big)\):
  the scalar factors move into the density (`map_algebraMap_mul_kMatrixDensity`,
  `kMatrixDensity_mul_map_algebraMap`), `trace_kMatrixDensity` takes the trace inside, and the
  trace of the product of matrices is the trace of the tensor product operator
  (`LinearMap.trace_eq_matrix_trace`).
- `exists_twistedCommutator_koszul`: `casimir_supertrace_eq` applied to \(d,H,P,\Theta,\Gamma\)
  with \(t=\Omega\), followed by `exists_twistedCommutator_of_eq` in \(S=R(\mathfrak g,K)\) with
  \(\theta=\sigma_*\) = `σ.distributionTransport`.

### The theorem

`eulerPoincareCasimirCommutator` takes \(W\) = the Harish-Chandra space of \(F\) with its
\((\mathfrak g_{\mathbb C},K)\)-module structure, \(\theta_W\) the restriction of \(\theta_F\), the basis of
`exists_kpBasis`, and `Module.finBasis` bases of \(W\) and \(\Lambda\mathfrak g_{\mathbb C}^*\), applies
`exists_twistedCommutator_koszul`, and identifies \(\tau\) with
`R.densityOperator (R.lefschetzDensity F θF (D.baseChange ℂ))` by
`sum_supertrace_eq_densityOperator` and `trace_map_eq_lefschetzDensity`.
