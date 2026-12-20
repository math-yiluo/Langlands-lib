# Integrality of toral differentials on the model Lie lattice

`Langlands.Endoscopy.Weighted.ToralIntegral.toralIntegralStatement` proves
[`ToralIntegralStatement`](ToralIntegral.md) with the hypotheses of the statement
and no others.

The setting is as follows. \(F\) is a nonarchimedean local field with valuation
ring \(\mathcal O\), and \(K=F^{\rm sep}\). \(B\) is an integral model of \(G\)
over \(\mathcal O\), and \(j:T\to G\) becomes a closed immersion over \(K\), with
\(T_K\) a split torus. The vector \(x\) lies in the Lie lattice of \(B\), and
\(\operatorname{Ad}(g)x_K=dj(\xi)\) for some \(g\in G(K)\) and some
\(\xi\in\operatorname{Lie}(T_K)(K)\). Write \(v_K\) for
`LocalField.algebraicExtensionAddValuation F K`, the additive valuation on \(K\)
normalized on \(F\). The proof shows \(v_K(d\chi(\xi))\ge 0\) for every
character \(\chi\) of \(T_K\).

The argument is the classical one: an eigenvalue of a matrix with entries in
\(\mathcal O\) is integral over \(\mathcal O\). On a split torus the character
differentials of \(\xi\) are the eigenvalues of its tangent matrix in a faithful
representation. Those with nonzero weight projectors generate the character
lattice.

## Roots of integral monic polynomials

`nonneg_of_aeval_eq_zero` says the following. Let \(L/F\) be algebraic and let
\(p\in F[X]\) be monic with coefficients in \(\mathcal O\). If \(p(y)=0\) for some
\(y\in L\), then \(v_L(y)\ge 0\).

The proof works with the spectral valuation \(|\cdot|\) on \(L\),
`LocalGalois.spectralValuation`, which is the valuation underlying \(v_L\).
\(|\cdot|\) extends the norm of \(F\) (`spectralNorm_extends`), and that norm is
at most \(1\) on \(\mathcal O\) by
`GaloisCohomology.Local.localNormedField_le_iff_vle`. Suppose \(|y|>1\), and
write \(p=X^d+\sum_{i<d}a_iX^i\). Then every term \(a_iy^i\) has absolute value
less than \(|y|^d\), so \(|y^d|=|\sum_{i<d}a_iy^i|<|y|^d\), a contradiction. The
argument copies `GaloisCohomology.Local.valuation_le_one_of_aeval_eq_zero`. So
\(|y|\le 1=|1|\). Then `LocalField.logAdditiveValuation_le_iff` turns this into
\(0=v_L(1)\le v_L(y)\).

## An integral characteristic polynomial

1. *A closed linear embedding of the model.* The valuation ring is a principal
   ideal domain. `IntegralLinearEmbedding.exists_closedEmbedding` gives a closed
   immersion \(\rho:B\to\mathrm{GL}_N\) over \(\mathcal O\), and \(\rho_F\) is its
   generic fibre representation of \(G\) (`IntegralModel.genericRep`).
2. *Integral tangent matrix.* The lattice hypothesis supplies \(X\) in the model
   Lie module with \(x=\) `IntegralExponential.modelTangent B X`. By
   `IntegralExponential.modelTangent_matrix`, the tangent matrix of \(\rho_F\) at
   \(x\) is the image of the \(\mathcal O\)-matrix \(M_0=d\rho(X)\). Write
   \(p\in F[X]\) for the image of the characteristic polynomial of \(M_0\). It is
   monic with coefficients in \(\mathcal O\).
3. *Extension and conjugation.* By `MatrixRepresentation.tangentMatrix_naturality`,
   the tangent matrix at \(x_K\) is the image of \(M_0\) in \(K\). By
   `MatrixRepresentation.tangentMatrix_conjugation`, the tangent matrix at
   \(\operatorname{Ad}(g)x_K\) is a conjugate of it. Its characteristic
   polynomial is therefore \(p\) mapped to \(K[X]\) (`Matrix.charpoly_mul_comm`,
   `Matrix.charpoly_map`). Call this tangent matrix \(D\).
4. *Transport to the torus.* Let \(\sigma\) be the base change to \(K\) of the
   representation \(\rho_F\circ j\) of \(T\). By `MatrixRepresentation.tangentMatrix_restrict`
   and `MatrixRepresentation.tangentMatrix_baseChange`, together with the
   hypothesis \(\operatorname{Ad}(g)x_K=dj(\xi)\), \(D\) is the tangent matrix of
   \(\sigma\) at \(\xi\).

## Eigenvalues on the split torus

Fix an isomorphism \(\varphi:T_K\cong\mathbb G_m^I\). Let \(t\) be the dual-number
point of \(\mathbb G_m^I\) corresponding to \(\xi\). For \(m\in\mathbb Z^I\) let
\(c_m\) be the coefficient of \(\varepsilon\) in the monomial \(t^m\).
`Lie.tangentMatrix_splitTorus_weight_sum`, applied to \(\sigma\), the inverse of
\(\varphi\) and the image of \(\xi\), gives
\[
  D=\sum_m c_m\,P_m ,
\]
where the \(P_m\) are the weight projectors
`CharacterRestrictionFiniteIndex.weight`. They satisfy \(P_mP_n=\delta_{mn}P_m\)
(`weight_mul_weight`). Hence \(DP_m=c_mP_m\) for every \(m\) with \(P_m\neq 0\).
Such an \(m\) lies in the finite weight support by `weight_apply_eq_zero`.

Suppose \(P_m\ne 0\). Some column \(v\) of \(P_m\) is nonzero, and
\((c_m-D)v=0\), so \(\det(c_m-D)=0\) by `Matrix.exists_mulVec_eq_zero_iff`. By
`Matrix.eval_charpoly` and step 3, \(c_m\) is a root of \(p\). The first section
then gives \(v_K(c_m)\ge 0\).

## From weights to all characters

The value of a character \(\chi\) at \(\xi\) is a unit
\(1+d\chi(\xi)\varepsilon\) of \(K[\varepsilon]\). The constant term is \(1\)
because the reduction of \(\xi\) is trivial
(`CocharacterDatum.characterValue_affineMap`, `CocharacterDatum.characterValue_one`).
So \(\chi\mapsto d\chi(\xi)\) is additive, by
`IndependentWeightProduct.characterValue_add`. Therefore
\[
  H=\{\chi : v_K(d\chi(\xi))\ge 0\}
\]
is a subgroup of the character lattice, since \(v_K(a+b)\ge\min(v_K a,v_K b)\) and
\(v_K(-a)=v_K(a)\).

`RelativeRoot.characterValue_eq_exponentValue` identifies \(d\chi(\xi)\) with
\(c_m\), where \(m\) is the exponent vector `characterExponents φ χ`. So the first
two sections put the character with exponent vector \(m\) in \(H\) whenever
\(P_m\ne 0\).

Finally, \(\sigma\) is a closed immersion. It is built from the closed immersions
\(j_K\) and \(\rho\) by base change (`IsClosedSubgroup.baseChange`), composition
(`IsClosedSubgroup.comp`) and isomorphisms (`IsClosedSubgroup.of_iso`). Hence
\(\varphi^{-1}\) followed by \(\sigma\) is a monomorphism, and
`CharacterRestrictionFiniteIndex.closure_weights_eq_top` says that the \(m\) with
\(P_m\ne 0\) generate \(\mathbb Z^I\). Since `characterExponents φ` is an
isomorphism, \(H\) is the whole character lattice. That is the assertion.

## Library results used

- [Closed linear embeddings over a principal ideal domain](../../GroupScheme/IntegralLinearEmbedding/ClosedEmbedding.md)
  and [the generic representation of an integral model](../../GroupScheme/IntegralModel/IntegralDiagonalRepresentation.md).
- [Model tangent matrices](HyperspecialExponential/LieFibre.md).
- [Tangent matrices of representations](../../GroupScheme/Lie/RepresentationDifferential.md)
  and [their base change and conjugation](../../GroupScheme/Lie/PrimePowerFieldExtension.md).
- [Split-torus tangent matrices as weight sums](../../GroupScheme/Lie/SplitTorusSemisimple.md)
  and [weight projectors and their generation](../../GroupScheme/Rational/CharacterRestrictionFiniteIndex.md).
- [Character values and exponent vectors](../../GroupScheme/Rational/TorusWeightLie.md),
  [character values under coefficient maps](../../GroupScheme/Torus/CocharacterDatum.md) and
  [additivity of character values](../../GroupScheme/Rational/IndependentWeightProductProof.md).
- [Base change of closed subgroups](../../GroupScheme/SubgroupBaseChange.md).
- [The normalized valuation on algebraic extensions](../../LocalField/AlgebraicExtensionValuation.md).
