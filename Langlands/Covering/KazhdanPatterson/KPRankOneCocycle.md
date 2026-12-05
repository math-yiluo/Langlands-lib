# The rank-one Weyl composition law

This module proves the rank-one case of Kazhdan–Patterson, *Metaplectic
forms*, Publ. Math. IHÉS 59 (1984), Theorem I.2.6 (printed pp. 67–68, PDF
pp. 34–35). The case is \(I'_sI'_s=1\) for the normalized intertwiners of
a simple reflection \(s\). It is stated as the cleared cocycle relation
`KPCanonicalCocycleAt` of the module
`Langlands.Covering.KazhdanPatterson.KPWeylCocycleReduction`.

The theorem is `kpCanonicalCocycleAt_simpleSwap`. Assumptions:

- \(F\) contains a primitive \(n\)-th root of unity;
- the pairing \(H\) of the torus formula is skew, with radical
  \(F^{\times n}\) in the first variable;
- \(g_1,g_2\) lift the simple reflection `simpleSwap i`.

Then the cleared relation holds for the Haar mass \(m=\mu(\mathcal O)\):
\[
d_s(Q_{z\circ s^{-1}})\,d_s(X_z)\;\kappa_{X,g_1g_2}(z)
 =a_s(Q)\,a_s(X)\;\kappa_{Q,g_1}(z\circ s^{-1})\,\kappa_{X,g_2}(z)
\]
on scalar functions, for every parameter \(z\). Here \(Q=X^{g_2}\), the
\(d\) are normalizing denominators and the \(a\) normalization scales. The
factors at \(s\cdot s=1\) equal \(1\).

## Factors

- `residueAbs_uniformizer_eq_inv_card`: \(|\varpi|=q^{-1}\), with \(q\)
  the residue cardinality.
- `kpInverseTateFactor_eq_ite_of_iff`, `kpInverseTateFactor_eq_ite`,
  `kpInverseTateFactor_abs_mul_eq_ite`: the reciprocal Euler factor of a
  character, of a character agreeing with \(\chi\) on units, and of its
  norm twist. Each is \(1-(\cdot)(\varpi)\) if \(\chi\) is unramified,
  and \(1\) otherwise.
- `forall_unit_eq_one_iff_conductor_eq_zero`: a continuous character is
  unramified exactly when its conductor is \(0\).
- `rankOne_constant_identity`: the arithmetic of the constant. Put
  \(r=q^{-1}\), \(T=\chi_z(\varpi)\), \(E=1-T\), \(E_Q=1-T^{-1}\),
  \(d_X=1-rT\), \(d_Q=1-rT^{-1}\) in the unramified case (conductor
  \(0\)), and all equal to \(1\) otherwise. Let
  \(a_s=|n|^{-1/2}q^{f/2}m^{-1}\). Suppose \(E_QI\) has the value of the
  outer integral, with \((1-r)S=|n|r^{\max(f,1)}m\) and
  \(\mu(\mathcal O^{\times n})=(1-r)m|n|/n\). Then
  \(d_Qd_X\varepsilon=a_s^2\varepsilon E_QI\). In the unramified case
  this is
  \[
  (1-rT^{-1})(1-rT)=r(1-T^{-1})(1-T)+(1-r)^2 ,
  \]
  and in the ramified case it is \(q^fr^f=1\).

## Proof of the theorem

1. Choose:
   - a vector \(f\) with \(S_f(1)\ne0\), a translate of a vector with a
     nonzero scalar value (`exists_scalarValue_ne_zero`);
   - its test vectors;
   - representatives \(R\) of \(F^\times/F^{\times n}\), which are finite
     by `kpLocalUnitPowerIndex`;
   - \(M=N_0+\sum_{d\in R}|\operatorname{ord}d|\) and
     \(N_d=M-\operatorname{ord}d\ge N_0\).
2. The relation is cleared and Laurent in \(z\)
   (`KPCanonicalCocycleAt.of_eqOn_open`). So it suffices to prove it on
   the open set \(U\) of parameters with two properties:
   - the twist \(X_z\) is regular (`exists_isOpen_dense_isKPRegular`);
   - \(z\circ s^{-1}\) lies in the convergence chamber of \(Q\).

   \(U\) is nonempty because the regular set is dense and the chamber is
   open and nonempty.
3. For \(z\in U\), the composite of the canonical maps is a constant \(a\)
   (`kpCanonicalScalarFamily_comp_eq_smul`). The lift \(g_1g_2\) of the
   identity acts by \(\varepsilon(g_1g_2)^{-1}\)
   (`kpCanonicalScalarFamily_one`).
4. `kpRankOne_eq_integral_outer` gives
   \(a=\varepsilon(g_1g_2)^{-1}E_Q\int\Phi\).
   `kpRankOne_mul_integral_outer` evaluates \(E_Q\int\Phi\) through the
   inner values \(V(1-M+k)=E\int_{K_{k+1}}G_\chi\).
   `one_sub_mul_tsum_integral_kpPowerUnitSet` evaluates the sum over
   \(k\), and `measureReal_unitPowerSet` gives the mass of
   \(\mathcal O^{\times n}\).
5. The factors \(d_s\) and \(a_s\) are computed from the simple-reflection
   lemmas of `Langlands.Covering.KazhdanPatterson.KPRankOneRegular`. The
   root character of the pullback is \(\chi_z^{-1}\), and the conductor
   scales of \(Q\) and \(X\) agree. `rankOne_constant_identity` concludes.

`simpleSwap_mul_self`: \(s\cdot s=1\).
