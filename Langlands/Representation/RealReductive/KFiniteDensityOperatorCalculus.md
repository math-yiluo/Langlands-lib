# Calculus of the operators \(h\,dk\) and \(X\in\mathfrak g_{\mathbb C}\) on \(C_c^\infty(G)\)

This module, namespace `Langlands.RealReductive.RealReductiveGroup`, proves identities between
the operators on \(C_c^\infty(G)\) (`R.smoothTestFunctions`) by which the Hecke algebra
\(R(\mathfrak g,K)\) of the module `KFiniteDistributionAlgebra` acts:

- `R.envelopingTestAction u` for \(u\in U(\mathfrak g_{\mathbb C})\): an element
  \(X\in\mathfrak g\) acts by the right-invariant derivative
  \((Xf)(x)=\frac{d}{dt}\big|_{t=0}f(x\exp tX)\), extended \(\mathbb C\)-linearly and
  multiplicatively;
- `R.densityOperator h` for \(h\colon G\to\mathbb C\) continuous on \(K\): the measure \(h\,dk\),
  acting by \(f\mapsto\big(x\mapsto\int_K h(k)f(xk)\,dk\big)\) with \(dk\) the Haar probability
  measure of \(K\) (`R.maximalCompactHaar`);

together with right translation and the transport by an automorphism \(\sigma\). These identities
are the analytic input for the Lefschetz relation
`Langlands.RealReductive.EulerPoincareCasimirCommutatorStatement`: the Koszul-type complex used
there is a matrix of such operators, and the \(K\)-average \(P_K\) below projects onto its
\(K\)-invariant part. The file contains no statement of that relation.

## Right translation and differentiation

- `rightTranslateTest g` is \(R_g f=(x\mapsto f(xg))\), a \(\mathbb C\)-linear endomorphism of
  \(C_c^\infty(G)\) (`rightTranslateTest_apply`).
- `envelopingTestAction_ι_tmul_apply`: \(c\otimes X\in\mathfrak g_{\mathbb C}\) acts by \(c\) times
  the invariant derivative along \(X\) (`groupDirectionalValue`).
- `hasDerivAt_mul_exp_groupDirectionalValue`: for smooth \(f\), that invariant derivative at \(g\)
  is the derivative at \(s=0\) of \(s\mapsto f(g\exp(sX))\). Proof: the chart of \(G\) at \(1\)
  is \(Y\mapsto\exp Y\), so the manifold derivative of \(y\mapsto f(gy)\) at \(1\) is the Fréchet
  derivative of \(Y\mapsto f(g\exp Y)\) at \(0\); compose with \(s\mapsto sX\).
- `rightTranslateTest_mul_envelopingTestAction_ι`: \(R_g\,X=\operatorname{Ad}(g)X\,R_g\) for
  \(X\in\mathfrak g_{\mathbb C}\) (`complexAdjoint`). On \(c\otimes Y\) this is the Library lemma
  `groupDirectionalValue_rightTranslation` together with `groupTangentConjugation_eq_adjoint`;
  the general case follows by additivity.

## Transport by an automorphism

For a smooth automorphism \(\sigma\) of \(G\) preserving \(K\) (`SmoothKAutomorphism`), with
transport \(\sigma_*T=\sigma^*\circ T\circ(\sigma^{-1})^*\) of the Library:

- `SmoothKAutomorphism.apply_mem_maximalCompact_iff`, `SmoothKAutomorphism.kRestrict`: \(\sigma\)
  restricts to a homeomorphic group automorphism of \(K\).
- `SmoothKAutomorphism.measurePreserving_kRestrict`: this restriction preserves \(dk\). The image
  of \(dk\) is again a Haar probability measure, and Haar probability measures on a compact group
  are equal (`Measure.isHaarMeasure_eq_of_isProbabilityMeasure`).
- `SmoothKAutomorphism.transport_densityOperator`: \(\sigma_*(h\,dk)=(h\circ\sigma^{-1})\,dk\), by
  the change of variables \(k\mapsto\sigma(k)\) in the integral.
- `SmoothKAutomorphism.transport_envelopingTestAction_ι_tmul` and
  `SmoothKAutomorphism.transport_envelopingTestAction_ι`: if \(D\) is a real linear map of
  \(\mathfrak g\) with \(\sigma(\exp X)=\exp(DX)\) for all \(X\), then \(\sigma_*\) sends the
  operator of \(X\in\mathfrak g_{\mathbb C}\) to that of \(D_{\mathbb C}X\). Both sides are
  derivatives at \(s=0\) of the same function \(s\mapsto f(x\exp(sDX))\), by
  `hasDerivAt_mul_exp_groupDirectionalValue` and uniqueness of derivatives.
- `SmoothKAutomorphism.transport_refl`: transport by the identity is the identity.

## Densities on \(K\)

- `kExtend e` extends a function \(e\) on \(K\) by \(0\) to \(G\); `densityOperator_kExtend_apply`
  computes \((e\,dk)f(x)=\int_K e(k)f(xk)\,dk\) for continuous \(e\), and `integrable_mul_test`
  gives the integrability of the integrand.
- `densityOperator_sum`, `densityOperator_smul`: \(h\mapsto h\,dk\) is linear on densities
  continuous on \(K\); `densityOperator_congr`: it depends only on \(h|_K\).

## The \(K\)-average \(P_K\)

Fix a finite index type \(\iota\) and a map \(E\colon K\to M_\iota(\mathbb C)\) with continuous
entries; matrices of operators act on \(\iota\to C_c^\infty(G)\).

- `kMatrixDensity E` is \(P_K(E)=(E(k)_{\alpha\beta}\,dk)_{\alpha\beta}\), the operator
  \(F\mapsto\int_K E(k)F(\cdot\,k)\,dk\).
- `kMatrixTranslate E k`, for a homomorphism \(E\), is the matrix \(E(k)R_k\), the action
  \(F\mapsto E(k)F(\cdot\,k)\) of \(k\in K\); `kMatrixTranslate_eq` writes it as the scalar matrix
  \(E(k)\) times the diagonal matrix \(R_k\). `matrix_mul_apply_apply` and
  `kMatrixTranslate_mul_apply_apply` evaluate products pointwise.

For a continuous representation \(E\) of \(K\):

- `kMatrixTranslate_mul_kMatrixDensity`: \(E(k)R_kP_K=P_K\). Pointwise this is
  \(\int_K E(kk')F(xkk')\,dk'=\int_K E(k')F(xk')\,dk'\), the left invariance of \(dk\)
  (`integral_mul_left_eq_self`).
- `kMatrixDensity_mul_of_forall`: if \(E(k)R_kM=M\) for all \(k\), then \(P_KM=M\): the integrand
  is constant and \(dk\) has mass one.
- `kMatrixDensity_mul_self`: \(P_K^2=P_K\); `kMatrixDensity_mul_mul_kMatrixDensity`: if
  \(E(k)R_kX=XE(k)R_k\) for all \(k\), then \(P_KXP_K=XP_K\).
- `envelopingTestAction_add_mul_kMatrixDensity`: for \(Z\in\mathfrak g\) with \(\exp(tZ)\in K\)
  for all \(t\), and \(E'\) the derivative of \(t\mapsto E(\exp tZ)\) at \(0\),
  \((\operatorname{diag}(Z)+E')P_K=0\). Proof: by the first item, the function
  \(t\mapsto\sum_\beta E(\exp tZ)_{\alpha\beta}\,(P_KF)_\beta(x\exp tZ)\) is constant, equal to
  \((P_KF)_\alpha(x)\); its derivative at \(0\), computed by the product rule and
  `hasDerivAt_mul_exp_groupDirectionalValue`, is the \(\alpha\)-entry of
  \((E'+\operatorname{diag}(Z))P_KF\) at \(x\). No differentiation under the integral is needed.

Further rules for continuous \(E\) (not necessarily a homomorphism) and scalar matrices
\(M\in M_\iota(\mathbb C)\), embedded as scalar operators:

- `map_algebraMap_mul_kMatrixDensity`, `kMatrixDensity_mul_map_algebraMap`:
  \(M\,P_K(E)=P_K(ME)\) and \(P_K(E)\,M=P_K(EM)\), by `densityOperator_sum` and
  `densityOperator_smul`.
- `map_transport_kMatrixDensity`: entrywise \(\sigma_*P_K(E)=P_K(E\circ\sigma^{-1})\).
- `trace_kMatrixDensity`: \(\operatorname{tr}P_K(E)=(\operatorname{tr}E(k))\,dk\).

## Membership in \(R(\mathfrak g,K)\)

- `isKFiniteDensity_kExtend_entry`: for a continuous representation \(E\) and scalar matrices
  \(M,M'\), each entry \(k\mapsto(ME(k)M')_{\alpha\beta}\) is a \(K\)-finite density
  (`IsKFiniteDensity`): it is continuous, and its left translates
  \(x\mapsto(ME(k)E(x)M')_{\alpha\beta}\) lie in the span of the finitely many functions
  \(x\mapsto(E(x)M')_{\gamma\beta}\).
- `mul_kMatrixDensity_mem`: if every entry of a matrix \(M\) of operators is the operator of an
  element of \(U(\mathfrak g_{\mathbb C})\), then every entry of \(M\,P_K(M'EM'')\) lies in
  `R.kFiniteDistributionAlgebra`: it is a sum of products \(u\cdot(h\,dk)\) with \(h\) a
  \(K\)-finite density, which are among the generators of that algebra (with \(\sigma\) the
  identity).
