# The modular character of the signed norm-one Harris line stabilizer

## Setting

Let \(E\) be a totally real field, \(F/E\) a totally imaginary quadratic
extension, and \(A\) a central simple \(F\)-algebra of degree \(r+1\) with an
involution of the second kind (`CentralSimpleUnitaryData`). The signature charts
`HarrisSignatureCharts` identify the real points \(G\) of the similitude group with
tuples of complex \((r+1)\times(r+1)\) matrices indexed by the real places of
\(E\), together with the real multiplier \(\nu\). At the distinguished place the
matrix \(P\) of \(g\) satisfies \(P^*JP=\nu J\) for
\(J=\operatorname{diag}(1,\dots,1,-1)\) (`signatureMatrix (r + 1) r`), the
Hermitian form of signature \((r,1)\).

Let \(G_1\) be the signed norm-one group \(\{g : \nu(g)^2=1\}\) (`normOne`), and
let \(r>0\). The column \(u=e_0+e_r\) (`harrisIsotropicColumn`) is isotropic for
\(J\). Let \(P_1\) (`harrisNormOneIsotropicLineStabilizer`) be the subgroup of
\(G_1\) whose distinguished matrix maps \(u\) to a nonzero complex multiple
\(a(p)\,u\); \(a\) is `harrisIsotropicLineCharacter`. Both groups are realized
as closed subgroups of the units of the real algebra
\(\prod_v M_{r+1}(\mathbb C)\times\mathbb R\) by `normOneSubgroupMatrixUnit`;
their Lie algebras are taken in that algebra. The Lie algebra of \(G_1\) is the
Lie algebra `sliceCentralizerMatrixLie D C 1` of the centralizer of the identity.

## Main result

`modularCharacter_harrisNormOneIsotropicLineStabilizer`: for \(p\in P_1\),
\[
\Delta_{P_1}(p)=\exp\bigl(2r\,\lambda(p)\bigr),
\]
where \(\Delta_{P_1}\) is Mathlib's `modularCharacter`, characterized by
\(\operatorname{map}(x\mapsto xg)\,\mu=\Delta(g)\,\mu\) for a left Haar
measure \(\mu\), and \(\lambda\) is
`harrisRealRankOneLogWeight`. On the stabilizer
\(\lambda(p)=\log|a(p)|-\tfrac12\log|\nu(p)|\)
(`harrisRankOneCompactLogWeight_on_stabilizer`), and \(|\nu(p)|=1\) on \(G_1\), so
\(\Delta_{P_1}(p)=|a(p)|^{2r}\). The topologies of \(G_1\) and \(P_1\) are
inherited from the real point group. The statement carries the instance
`[Module.Finite ℚ A]`, supplied by `D.finite_rat`; it gives the
topological-group and local-compactness results used for the modular
character.

This agrees with the classical value for the real rank-one group
\(U(r,1)\). The nilradical of the minimal parabolic subgroup fixing an
isotropic line has restricted-root spaces of real dimensions \(2(r-1)\) and
\(1\). The positive split element scaling the line by \(t>0\) acts on them by
\(t\) and \(t^2\), so its absolute adjoint determinant on the nilradical is
\(t^{2(r-1)+2}=t^{2r}\). In a Langlands decomposition \(p=m\,a_t\,n\) with
\(m\) compact, \(a_t\) positive split and \(n\) unipotent, the split parameter
is \(t=|a(p)|\), and the compact and unipotent factors contribute absolute
determinant one.

## Proof

1. **Tangent evaluation.** `harrisTangentEvaluation` sends \(X\) in the Lie
   algebra \(\mathfrak g\) of \(G_1\) to the class of \(X_du\) in
   `HermitianIsotropicTangent.Tangent J u`, the real hyperplane
   \(\{x:\operatorname{Re}\langle u,x\rangle=0\}\) modulo the complex line
   \(\mathbb Cu\). The distinguished coordinate is skew for \(J\)
   (`skew_of_mem_sliceCentralizerMatrixLie_one`), so \(X_du\) lies in the
   hyperplane. The map is surjective (`harrisTangentEvaluation_surjective`):
   a skew matrix with prescribed value at \(u\) exists by
   `exists_skew_mulVec_eq_of_normalFunctional_eq_zero`, using the companion
   \(e_0\) with \(\langle e_0,u\rangle=1\) (`pairing_harrisIsotropicCompanion`),
   and placed at the distinguished coordinate it lies in \(\mathfrak g\).

2. **Kernel.** `harrisTangentEvaluation_eq_zero_iff`: the kernel is the Lie
   algebra \(\mathfrak p\) of \(P_1\) (`harrisStabilizerMatrixLie`). If
   \(X_du=cu\), then \(\exp(tX_d)u=e^{tc}u\) (`exp_smul_mulVec_of_mulVec_eq`),
   so \(\exp(tX)\in P_1\) for all \(t\). Conversely, if \(\exp(tX)\in P_1\)
   for all \(t\), the curve \(t\mapsto\exp(tX_d)u\) stays in the closed real
   subspace \(\mathbb Cu\), and so does its derivative \(X_du\) at \(0\).

3. **Equivariance.** For \(g\) in the matrix image of \(G_1\) with
   \(P=g_d\), \(Pu=au\), set \(Q=a^{-1}P\), so \(Qu=u\) and
   \(Q^*JQ=qJ\) with \(q=\nu/|a|^2\) (`signature_similitude_smul`,
   `signature_similitude_of_mem_ambient`). Then
   `harrisTangentEvaluation_adjoint`:
   the evaluation of \(\operatorname{Ad}(g)X=gXg^{-1}\) is
   `tangentAction` of \(Q\) applied to the evaluation of \(X\), since
   \(PX_dP^{-1}u=a^{-1}PX_du\).

4. **Determinants.** By 2 and 3, \(\operatorname{Ad}(p)\) preserves
   \(\mathfrak p\) inside \(\mathfrak g\), and the evaluation identifies
   \(\mathfrak g/\mathfrak p\) with the tangent space. Multiplicativity of the
   determinant along the invariant subspace (`LinearMap.det_eq_det_mul_det`)
   gives `det_adjoint_harrisAmbient_eq_mul`:
   \(\det\operatorname{Ad}_{\mathfrak g}(p)=
   \det\operatorname{Ad}_{\mathfrak p}(p)\cdot\det(\text{tangent action of }Q)\).

5. **Unimodularity.** \(G_1\) is unimodular (`isMulRightInvariant_normOne`), so
   its modular character is trivial (`modularCharacter_normOne_eq_one`). It
   transfers to the matrix image through `normOneSubgroupMatrixEquiv` and
   `modularCharacter_continuousMulEquiv`, and the adjoint formula
   `modularCharacter_eq_absDetAdjoint` gives
   \(|\det\operatorname{Ad}_{\mathfrak g}(g)|=1\)
   (`abs_det_adjoint_harrisAmbient`).

6. **Conclusion.** `abs_det_tangentAction_mul_abs` gives
   \(|\det(\text{tangent action of }Q)|\cdot|q|=|q|^{r+1}\), and
   \(|q|=|a|^{-2}\), so the tangent determinant has absolute value
   \(|a|^{-2r}\). Hence \(|\det\operatorname{Ad}_{\mathfrak p}(p)|=|a|^{2r}\).
   The adjoint formula `modularCharacter_eq_absDetAdjoint` on the matrix image
   of \(P_1\), transported to \(P_1\) by `normOneSubgroupMatrixEquiv`, gives
   \(\Delta_{P_1}(p)=|a(p)|^{2r}=\exp(2r\log|a(p)|)=\exp(2r\lambda(p))\).
