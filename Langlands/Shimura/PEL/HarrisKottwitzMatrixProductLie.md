# The Lie algebra action on the product realization

The module `Langlands.Shimura.PEL.HarrisKottwitzMatrixProductHilbert` realizes
the signature unitary group \(U\) = `HarrisUnitaryGroup n I d` on \(m\) copies of
a realization \(R\) of the distinguished factor, by \((a,c)\mapsto
\tau(c)\otimes R(a)\) through the product isomorphism
\(e\colon U_1\times J\to U\) (Kottwitz, *On the \(\lambda\)-adic representations
associated to some simple Shimura varieties*, §1, p. 655, for the product of
unitary groups). This module equips the compact-finite vectors of that
realization with the Lie action \(1\otimes R(Y_d)+d\tau(Y)\otimes1\) and proves
the Harish-Chandra module axioms under the stated hypotheses on \(d\tau\),
together with differentiation of the group action along exponential curves.

## Tensor Lie actions on tuples

For a complex vector space \(V\), an operator \(a\) on \(V\) and a matrix
\(b\in M_m(\mathbb C)\), `matrixTensorLieOperator a b` is the operator
\((f_i)_i\mapsto\bigl(a(f_i)+\sum_l b_{il}f_l\bigr)_i\) on \(V^m\), that is,
\(1\otimes a+b\otimes1\). `sum_matrix_mul_smul` is the identity
\(\sum_l(PQ)_{il}f_l=\sum_jP_{ij}\sum_lQ_{jl}f_l\). For a complex Lie algebra
\(\mathfrak g\), a Lie algebra homomorphism \(A\colon\mathfrak g\to\operatorname{End}V\)
and a Lie algebra homomorphism \(B\colon\mathfrak g\to M_m(\mathbb C)\),
`matrixTensorLie A B` is the Lie algebra homomorphism
\(Y\mapsto 1\otimes A(Y)+B(Y)\otimes1\). It preserves brackets because the
operators \(1\otimes A(Y)\) and \(B(Z)\otimes1\) commute, and because, by
`sum_matrix_mul_smul`, composing two operators \(B(Y)\otimes1\) and
\(B(Z)\otimes1\) gives \(B(Y)B(Z)\otimes1\).

## Projections to the factors

Write \(\mathrm{pr}\colon U\to U_1\) for `harrisFactorProjection`,
\(\mathrm{pr}_L\) for the Lie algebra projection `harrisFactorLieProjection`,
\(K\) and \(K_1\) for the compact testing subgroups `harrisUnitaryCompact n I d`
and `harrisUnitaryCompact n Unit ()`, and \(P\), \(P_1\) for the pairs
`harrisUnitaryStabilizerPair`. `harrisMatrixUnitaryProductEquiv_symm_fst` says
that the first component of \(e^{-1}(g)\) is \(\mathrm{pr}(g)\).
`harrisMatrixCompactFactorProjection` (\(K\to K_1\)) and
`harrisMatrixCompactComplementProjection` (\(K\to J\)) are the two components of
\(e^{-1}\) on \(K\); both are continuous. Further:

- `harrisMatrixProjection_tangent`: if \(\gamma\) is a curve in \(U\) tangent to
  \(X\) (`IsHarrisUnitaryTangent`: \(\gamma(0)=1\) and entrywise derivative \(X\)
  at \(0\)), then \(\mathrm{pr}\circ\gamma\) is tangent to \(\mathrm{pr}_L(X)\);
- `harrisMatrixProjection_realForm`: \(\mathrm{pr}_L\) maps the real form
  `harrisUnitaryRealForm n I d` into `harrisUnitaryRealForm n Unit ()`;
- `harrisMatrixProjection_exp`: \(\mathrm{pr}\) maps the exponential curve
  `harrisUnitaryExpCurve` of \(Y\) to the exponential curve of
  \(\mathrm{pr}_L(Y)\);
- `harrisMatrixProjection_ad`: \(\mathrm{pr}_L(\mathrm{Ad}(k)X)=
  \mathrm{Ad}(k_1)\,\mathrm{pr}_L(X)\), where \(k_1\) is the \(K_1\)-component
  of \(k\).

## The action on compact-finite vectors

Let \(H_{\mathrm{fin}}\) be the \(K\)-finite vectors of the product realization
and \(V_{\mathrm{fin}}\) the \(K_1\)-finite vectors of \(R\), each with its
representation of the compact group (`FiniteVectors.representation`). By the
coordinate description of finite vectors in the Hilbert module,
`harrisMatrixProductFiniteEquiv` is the linear equivalence
\(\Phi\colon H_{\mathrm{fin}}\to V_{\mathrm{fin}}^m\) taking coordinates.
`harrisMatrixProductFinite_coord_action` gives
\(\Phi(k\cdot x)_i=\sum_l\tau(c_k)_{il}\,R(k_1)\,\Phi(x)_l\), where \(k_1\) and
\(c_k\) are the two components of \(k\in K\).

Given a Lie algebra homomorphism \(d\tau\colon\) `HarrisUnitaryLieAlgebra n I`
\(\to M_m(\mathbb C)\), `harrisMatrixProductLie n d R τ dτ` is the conjugate by
\(\Phi\) (`LinearEquiv.lieConj`) of
`matrixTensorLie (R.lie.comp prL) dτ`. By `harrisMatrixProductFinite_coord_lie`,
\[
  \Phi(Y\cdot x)_i = R(\mathrm{pr}_L Y)\,\Phi(x)_i+\sum_l d\tau(Y)_{il}\,\Phi(x)_l .
\]

## Statement

`HarrisMatrixProductLieStatement n d R τ dτ` assumes:

1. \(\tau\) is continuous;
2. for every curve \(\gamma\) in \(U\) tangent to \(X\), each matrix entry
   \(t\mapsto\tau(c(t))_{il}\), where \(c(t)\) is the \(J\)-component of
   \(e^{-1}(\gamma(t))\), has derivative \(d\tau(X)_{il}\) at \(t=0\);
3. for \(k\in K\) and every \(X\), \(\tau(c_k)\,d\tau(X)=d\tau(\mathrm{Ad}(k)X)\,\tau(c_k)\).

It concludes that the compact action and `harrisMatrixProductLie` form a
\((\mathfrak g,K)\)-module for the pair \(P\) (`HarishChandraPair.IsGKModule`):
every vector is \(K\)-finite; every matrix coefficient
\(k\mapsto\ell(k\cdot x)\), for an arbitrary linear functional \(\ell\), is
continuous; along every curve in \(K\) tangent to \(X\), the coefficient has
derivative \(\ell(X\cdot x)\) at \(0\); and \(k\cdot(X\cdot x)=
(\mathrm{Ad}(k)X)\cdot(k\cdot x)\). It also concludes that for \(Y\) in the real
form and \(x\in H_{\mathrm{fin}}\), the curve
\(t\mapsto\exp(tY)\cdot x\) in \(H\) has derivative \(Y\cdot x\) at \(0\).

## Proof

`harrisMatrixProductLie_statement` reduces every matrix coefficient to the
coordinates. A linear functional \(\ell\) on \(H_{\mathrm{fin}}\) is the sum of
the functionals \(\ell_i\) on \(V_{\mathrm{fin}}\) obtained from the coordinate
inclusions, so \(\ell(x)=\sum_i\ell_i(\Phi(x)_i)\).

- Finiteness is `isFiniteVector_continuousFinite`.
- Continuity: by `harrisMatrixProductFinite_coord_action`, a coefficient is a
  finite sum of products of a matrix entry of \(\tau\) composed with the
  continuous \(J\)-component and a coefficient of \(R\) composed with the
  continuous \(K_1\)-component.
- Derivative along tangent curves: the product rule, with hypothesis 2 for the
  entries of \(\tau\) and the derivative axiom of \(R\) along the projected curve
  (`harrisMatrixProjection_tangent`). At \(t=0\) both components are the identity,
  which leaves \(R(\mathrm{pr}_LX)\Phi(x)_i+\sum_ld\tau(X)_{il}\Phi(x)_l\).
- Equivariance: the \(R\)-part uses the equivariance axiom of \(R\) and
  `harrisMatrixProjection_ad`. The matrix part uses hypothesis 3, rewritten with
  `sum_matrix_mul_smul`.
- Exponential curves: in coordinates the curve is
  \(t\mapsto\bigl(\sum_l\tau(c(t))_{il}\,R(\mathrm{pr}\,\gamma(t))\,x_l\bigr)_i\)
  for \(\gamma=\) `harrisUnitaryExpCurve Y`. The exponential curve is tangent to
  \(Y\) (`isHarrisUnitaryTangent_expCurve`). Its projection is the exponential
  curve of \(\mathrm{pr}_LY\) (`harrisMatrixProjection_exp`), along which \(R\)
  differentiates to \(R(\mathrm{pr}_LY)\) (`R.differentiates`). The product rule
  in each coordinate gives the derivative, and `PiLp.hasFDerivAt_toLp` transfers
  it from \(V^m\) to \(H\).
