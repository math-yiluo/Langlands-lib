# Proof: realizing a Weyl cocycle by a torus transporter

`Langlands.Endoscopy.Weighted.diagramWeylRealization` proves exactly
`DiagramWeylRealizationStatement` from the unchanged module
[`Langlands.Endoscopy.Weighted.DiagramWeylRealization`](DiagramWeylRealization.md). The
statement page gives the source (an auxiliary assertion for the converse in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §2.6, p. 125) and the notation used here.
The helper results are in the namespace
`Langlands.Endoscopy.Weighted.DiagramWeylRealizationProof`.

## Notation

\(F\) has characteristic zero, \(K\) is an algebraic closure of \(F\) and
\(\Gamma=\operatorname{Aut}(K/F)\) (`K ≃ₐ[F] K`). The group \(G\) is quasi-split,
\(r:R\to G\) is a maximal \(F\)-torus, and \(T\subseteq G(K)\) is the image of \(R(K)\)
(`affinePointsTarget R.toGrp r A`, with \(A\) = `CommAlgCat.of F K`). For a group \(M\) over
\(F\) and an \(F\)-algebra \(B\), \(\operatorname{Lie}(M)_B\) is `Additive (lieKernel M B)`,
the kernel of \(M(B[\varepsilon])\to M(B)\). We write

- \(\iota\) = `Lie.targetMapLinear r K` : \(\operatorname{Lie}(R)_K\to\operatorname{Lie}(G)_K\),
  which is injective because \(r\) is a closed immersion;
- \(\sigma_*\) = `lieKernelMapLinear G σ.toAlgHom` for \(\sigma\in\Gamma\), a
  \(\sigma\)-semilinear map;
- \(\operatorname{Ad}\) = `adjoint G K`, the adjoint action of \(G(K)\) on
  \(\operatorname{Lie}(G)_K\);
- \(Z_K\) = `lieKernelMapLinear M (Algebra.ofId F K) Z` for \(Z\in\operatorname{Lie}(M)_F\).

The proof follows the route sketched on the statement page, with two changes. The regular
starting vector is taken \(F\)-rational, so every \(\sigma_*\) fixes it and the finite
extension \(E\) is only used to make \(n\) constant on \(\operatorname{Aut}(K/E)\). The average
runs over the \(F\)-embeddings \(\varphi:E\to K\), each extended to an automorphism
\(\sigma_\varphi\) of \(K\), so \(E\) need not be Galois.

## General helpers

- `exists_forall_ne_zero`: finitely many nonzero linear maps on a vector space over an
  infinite field have a common point where none of them vanishes. A vector space over an
  infinite field is not a finite union of proper subspaces
  (`Subspace.biUnion_ne_univ_of_top_notMem`).
- `exists_algEquiv_extend`: for a normal extension \(K/F\), every \(F\)-embedding of an
  intermediate field into \(K\) extends to an automorphism of \(K\) (`AlgHom.liftNormal`).
- `conj_mem_iff`: if conjugation by \(n\) maps a subgroup \(T\) onto itself, then
  \(ntn^{-1}\in T\iff t\in T\).
- `isAffineHom_of_isClosedSubgroup`, `locallyOfFiniteType_of_isClosedSubgroup`: a
  commutative closed subgroup of an affine group, or of a group locally of finite type, has
  the same property. Its structure morphism is a closed immersion followed by that of the
  ambient group.

## Normalizers preserve the Lie algebra of the torus

`pointsEquiv` is `GaloisPointComparison.baseChangeCoeffEquiv`, which identifies the rational
points of the base change \(M_K\) with \(M(K)\). `pointsEquiv_comp` is its naturality, and
`constantPoint_eq` compares the constant dual-number points on both sides.

`adjoint_mem_range_of_normalizes`: let \(K\) be algebraically closed and \(R_K\) split. If
\(n\in G(K)\) normalizes \(T\), then \(\operatorname{Ad}(n)\) maps
\(\iota(\operatorname{Lie}(R)_K)\) into itself. Transported to a rational point \(n'\) of
\(G_K\), the element normalizes the rational points of the split maximal torus
\(R_K\to G_K\). By `normalizerPointsInfiniteField` it lies in `normalizerPoints`, so
`mem_normalizerPoints` gives an automorphism of \(R_K\) realized by conjugation by \(n'\)
(`IsNormalizingPoint.conj_comp`). Evaluating this at the dual-number points over
\(K[\varepsilon]\) and comparing coefficients by `Lie.affineBaseChangeEquiv` shows that
\(n\,\iota(x)\,n^{-1}\) comes from \(R\). `RankOneWeylCriterion.mem_range_targetMapLinear`
concludes.

## The twisted action

- `twist g σ` is \(\operatorname{Ad}(g)\circ\sigma_*\), a \(\sigma\)-semilinear endomorphism of
  \(\operatorname{Lie}(G)_K\). `twist_twist` shows
  \(\operatorname{twist}(g,\sigma)\circ\operatorname{twist}(h,\tau)
  =\operatorname{twist}(g\,\sigma(h),\sigma\tau)\), using `adjoint_naturality` and
  `lieKernelMap_comp`. `twist_one` is the case \(g=1\).
- `adjoint_comm` and `adjoint_torus`: points of the commutative group \(R\) act trivially on
  \(\operatorname{Lie}(R)_K\), so \(\operatorname{Ad}(r(s))\) fixes
  \(\iota(\operatorname{Lie}(R)_K)\). Consequently `twist_mul_torus`:
  \(\operatorname{twist}(g\,r(s),\sigma)=\operatorname{twist}(g,\sigma)\) on
  \(\iota(\operatorname{Lie}(R)_K)\).
- `twist_cocycle`: by the cocycle law modulo \(T\),
  \(\operatorname{twist}(n_\sigma,\sigma)\circ\operatorname{twist}(n_\tau,\tau)
  =\operatorname{twist}(n_{\sigma\tau},\sigma\tau)\) on \(\iota(\operatorname{Lie}(R)_K)\).

## Rational vectors and averaging

- `exists_fixingSubgroup`: a locally constant function on \(\Gamma\) is constant, with value
  at \(1\), on the fixing subgroup of some finite-dimensional intermediate field \(E\)
  (`krullTopology_mem_nhds_one_iff`).
- `lieKernelMapLinear_ofId_fixed`: \(\sigma_*(Z_K)=Z_K\) for \(Z\in\operatorname{Lie}(M)_F\),
  since \(\sigma\) composed with \(F\to K\) is \(F\to K\).
- `exists_rational_ne_zero`: let \(F\) be infinite and \(M\) affine and locally of finite
  type. Finitely many nonzero \(K\)-linear forms \(L_j\) on \(\operatorname{Lie}(M)_K\) admit
  \(\xi\in\operatorname{Lie}(M)_F\) with \(L_j(\xi_K)\neq0\) for all \(j\). The forms
  \(\xi\mapsto L_j(\xi_K)\) are \(F\)-linear. Each is nonzero: otherwise \(L_j\) vanishes on
  the image of every \(c\otimes\xi\) under the scalar-extension isomorphism
  `Lie.kernelScalarExtension` \(K\otimes_F\operatorname{Lie}(M)_F\cong
  \operatorname{Lie}(M)_K\), hence everywhere. Then `exists_forall_ne_zero` applies.
- `exists_twist_fixed`: let \(\xi_0\in\operatorname{Lie}(R)_K\) be fixed by every
  \(\sigma_*\), with \(L_j(\xi_0)\neq0\) for finitely many \(K\)-linear forms \(L_j\). Then
  some \(y\in\operatorname{Lie}(R)_K\) has \(L_j(y)\neq0\) for all \(j\) and
  \(\operatorname{twist}(n_\sigma,\sigma)(\iota y)=\iota y\) for all \(\sigma\).

  The proof takes \(E\) from `exists_fixingSubgroup`. The cocycle law at \((1,1)\) gives
  \(n_1\in T\). Put \(\psi(\sigma)=\operatorname{twist}(n_\sigma,\sigma)(\iota\xi_0)\). Then
  \(\psi(u)=\iota\xi_0\) for \(u\) fixing \(E\) and
  \(\operatorname{twist}(n_\tau,\tau)\psi(\sigma)=\psi(\tau\sigma)\), so \(\psi(\sigma)\)
  depends only on \(\sigma|_E\). By `adjoint_mem_range_of_normalizes`,
  \(\psi(\sigma)=\iota(y_\sigma)\). For \(a\in E\) let
  \[
    Y(a)=\sum_{\varphi:E\to K}\varphi(a)\,y_{\sigma_\varphi}.
  \]
  Semilinearity and the bijection \(\varphi\mapsto\tau\circ\varphi\) of the embeddings
  (`Fintype.sum_equiv`) show that \(\iota Y(a)\) is twist-fixed. The map
  \(a\mapsto L_j(Y(a))\) is the combination
  \(\sum_\varphi L_j(y_{\sigma_\varphi})\,\varphi\). Its coefficient at the inclusion
  \(E\subseteq K\) is \(L_j(\xi_0)\neq0\). By the linear independence of the embeddings
  (`linearIndependent_toLinearMap`), this form is nonzero. Then `exists_forall_ne_zero` over
  the infinite field \(F\) gives \(a\), and \(y=Y(a)\).

## The main theorem

`diagramWeylRealization` first records that \(K\) is algebraically closed of characteristic
zero, that \(F\) is infinite, and that \(G\) is affine and smooth (it is connected reductive,
being quasi-split). The torus \(R\) is affine and locally of finite type. \(R_K\) is split by
`AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure`, since \(K\) is a
separable closure of the perfect field \(F\). Let
\(d\) = `GaloisPinningData.ofSplittingField hG R r hr K hsplit`, whose torus and inclusion are
\(R\) and \(r\), and \(p\) = `d.toSplitPinning`.

1. **Root differentials.** For each root index \(i\), \(L_i\) is the differential
   `Facet.InitialExpansion.differential` of the root \(\alpha_i\), composed with the inverse of
   `Lie.kernelBaseChangeLinearEquiv F K R.toGrp K`. Its value at the tangent vector
   `Lie.cocharacterTangent` of the coroot \(\alpha_i^\vee\) is
   \(\langle\alpha_i,\alpha_i^\vee\rangle=2\) (`Lie.characterValue_cocharacterTangent_snd`,
   `pairing_same`). This is nonzero in characteristic zero.
2. **A regular twist-fixed vector.** `exists_rational_ne_zero` gives
   \(\xi\in\operatorname{Lie}(R)_F\) with \(L_i(\xi_K)\neq0\).
   `lieKernelMapLinear_ofId_fixed` shows that \(\xi_K\) is Galois fixed, and
   `exists_twist_fixed` gives \(y\). The corresponding \(t\in\operatorname{Lie}(R_K)_K\) has
   every root differential nonzero.
3. **Rationality.** \(X=\iota y\) is the vector of `QuasiSplitRegularLieOrbitRationalStatement`
   attached to \(t\) (`Lie.kernelBaseChangeEquiv_target`), and
   \(\operatorname{Ad}(n_\sigma)\sigma_*X=X\). `quasiSplitRegularLieOrbitRational` gives
   \(Y\in\operatorname{Lie}(G)_F\) and \(g\in G(K)\) with \(\operatorname{Ad}(g)Y_K=X\). The
   transporter is \(c=g\).
4. **The torus defect centralizes \(X\).** Let \(v=n_\sigma\,\sigma(g)\,g^{-1}\). Then
   \(\operatorname{Ad}(g^{-1})X=Y_K\), and
   \(\operatorname{Ad}(\sigma(g))Y_K=\sigma_*(\operatorname{Ad}(g)Y_K)=\sigma_*X\) by
   `adjoint_naturality` and `lieKernelMapLinear_ofId_fixed`. Finally
   \(\operatorname{Ad}(n_\sigma)\sigma_*X=X\), so \(\operatorname{Ad}(v)X=X\).
5. **The centralizer is the torus.** `Ngo.toralTangent` gives the toral point of \(t\). The
   root discriminant is a unit there: by `Ngo.rootDiscriminant_val` it is the product of the
   root differentials at \(t\). The order of the Weyl group (`Ngo.finite_weylGroup`) is a unit
   in characteristic zero. So `GeometricLie.full_of_pinning`, applied with
   `GeometricLie.weylUnitCentralizer`, shows that the full centralizer of \(X\) is represented
   by \(r\). `GeometricLie.exists_torus_point_of_full` gives \(s\in R(K)\) with
   \(r(s)=v\), so \(v\in T\).
6. **Conclusion.** \(n_\sigma\bigl(n_\sigma^{-1}c\,\sigma(c)^{-1}\bigr)n_\sigma^{-1}=v^{-1}\in
   T\), and `conj_mem_iff` with the normalizing hypothesis gives
   \(n_\sigma^{-1}c\,\sigma(c)^{-1}\in T\).

The main theorem is elaborated with `maxHeartbeats` raised to 2000000.
