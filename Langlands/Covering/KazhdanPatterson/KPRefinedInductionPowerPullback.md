# Relative covered induction on the determinant-power subgroup, pulled back to the blocks

This module describes the normalized induction inside a covered coarse Levi subgroup of a
Kazhdan–Patterson type cover of \(\mathrm{GL}_r(F)\), after two operations.

1. Restriction to the subgroup of the Levi whose block determinants are \(n\)-th powers.
2. Pullback to the product of the corresponding subgroups of the separate block covers.

In both cases the result is again a smooth induction, from the preimage of the relative parabolic,
of the restricted inducing action.

Kaplan–Lapid–Zou (*Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field*, Proposition 5.1) show that parabolic
induction commutes with the metaplectic tensor product. They use the equivalences of categories
attached to special pairs (their §3–§4). This module and `KPBlockInductionPowerTensor` serve a more
direct comparison. Both the relative induction inside a Levi and the tensor product of the block
inductions are restricted to determinant-power subgroups, where the cover is a central product of
the block covers. This module treats the Levi side.

## Setting

Fix a block shape \(B\) of \(r\), a refinement \(S\) of \(B\), a central two-cocycle \(\sigma\) of
\(\mathrm{GL}_r(F)\) with values in the \(n\)-th roots of unity, local splitting data \(D\), and
\(n\neq0\) in \(F\). Write

- \(M\) = `leviPreimage B σ`, the preimage in the cover of the block-diagonal Levi of \(B\);
- \(T\) = `kpParabolicTriple σ D hn (B.flatten S)`, the covered standard parabolic of the flattened
  (refined) shape, and \(P' = T.P\cap M\) the relative parabolic inside \(M\);
- \(N_0\) = `coveredLeviPowerOpenSubgroup B n σ hn D`, the open subgroup of \(M\) of elements whose
  image has every diagonal block with determinant in \((F^\times)^n\);
- \(\hat N=\prod_i N_i\), where \(N_i\) = `powerFactorPreimage B n κ H c i` is the corresponding
  determinant-power subgroup of the \(i\)-th block cover (cocycle `twistedBlockCocycle B κ H c i`).
  Here \(\kappa_i\) are the block cocycles, \((H,c)\) the determinant twist, `m` the map data
  identifying the block Levi cocycle `blockLeviCocycle B κ H c` with \(\sigma\) on the Levi, \(D_i\)
  the local splitting data of the block covers, and `hB : 0 < B.length`.

The relative induction of a smooth representation \(A\) of the fine covered Levi is
`(refinedCoveredInductionFunctor B S σ D hn).obj A` (module `RefinedCoverFirstAdjunction`): normalized
smooth induction from \(P'\) to \(M\). Its inducing action \(\alpha\) on \(P'\) is
`inducingRepresentation (refinedCoveredDecomposition B S σ D hn) _ A'`, where \(A'\) is \(A\) pulled
back to \(P'\cap\) (fine Levi).

## Restriction to the determinant-power subgroup

- `refinedParabolic_factor_power`: every \(x\in M\) is a product \(p\,y\) with \(p\in P'\) and
  \(y\in N_0\). The Library theorem `leviPreimage_factor_refined_power` (module `KPRefinedPowerLevi`)
  writes \(x\) as an element of the fine covered Levi times an element of \(N_0\), and the fine Levi
  lies in the covered parabolic \(T.P\) (`kpParabolicTriple`'s `M_le_P`).
- `refinedInductionPowerEquiv A`: the restriction of the relative induction to \(N_0\) is
  isomorphic to smooth induction from \(P'\cap N_0\) to \(N_0\) of the restriction of \(\alpha\):
  \[
  \big(\mathrm{Ind}_{P'}^{M}\alpha\big)\big|_{N_0}\;\cong\;\mathrm{Ind}_{P'\cap N_0}^{N_0}\big(\alpha|_{P'\cap N_0}\big).
  \]
  This is `Induction.openSubgroupInductionEquiv` (module `Induction.OpenSubgroupRestriction`), which
  applies to an open subgroup \(K\) with \(G=PK\). The isomorphism is restriction of functions.

## Pullback to the product of the block covers

- `coarsePowerQuotient`: the homomorphism \(q\colon\hat N\to N_0\). It is the central product map
  `coarsePowerProjection` (module `RefinedCoverRadical`) with its codomain restricted to \(N_0\).
  `coe_coarsePowerQuotient` records that the two maps agree.
- `coarsePowerQuotient_surjective`: \(q\) is surjective. The local ambient power presentation
  (`localAmbientPowerPresentation`) maps \(\hat N\) onto `powerLeviPreimage B n σ`, the preimage in
  the ambient cover of the block matrices with \(n\)-th power block determinants, and
  `coveredLeviPowerEquiv` identifies that preimage with \(N_0\).
- `coarsePowerQuotient_continuous_isOpenMap`: with the block topologies given by the splitting data
  \(D_i\), \(q\) is continuous and open. The presentation is an open quotient map
  (`localAmbientPowerPresentation_isOpenQuotientMap`), and `coveredLeviPowerEquivContinuous` is a
  homeomorphism.
- `refinedInductionPowerPullbackEquiv A`: pulled back along \(q\), the restriction to \(N_0\) is
  isomorphic to smooth induction on \(\hat N\) from \(q^{-1}(P'\cap N_0)\) of the pullback of
  \(\alpha|_{P'\cap N_0}\):
  \[
  \big(\mathrm{Ind}_{P'}^{M}\alpha\big)\big|_{N_0}\circ q\;\cong\;
  \mathrm{Ind}_{q^{-1}(P'\cap N_0)}^{\hat N}\big(\alpha\circ q\big).
  \]
  It composes `refinedInductionPowerEquiv`, pulled back along \(q\) by `Clifford.equivComp`, with
  `Induction.smoothQuotientInductionEquiv` (module `Induction.SmoothQuotientInflation`): inflation
  of a smooth induction along a continuous open surjection.

## Provenance

The statements are standard properties of smooth induction for totally disconnected groups: Mackey
restriction to an open subgroup \(K\) with \(G=PK\), and inflation along an open surjection. They are
applied here to the covered Levi of the flattened shape inside the coarse covered Levi. The
factorization \(M=P'N_0\) and the central product presentation of \(N_0\) by the block covers are
Library results about Kazhdan–Patterson type covers.
