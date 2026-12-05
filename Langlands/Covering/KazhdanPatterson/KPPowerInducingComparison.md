# The relative and block inducing actions on the determinant-power subgroups

The modules `KPRefinedInductionPowerPullback` and `KPBlockInductionPowerTensor` write two
representations of the product \(\hat N=\prod_i N_i\) of the blockwise determinant-power preimages
of a Kazhdan–Patterson type cover as smooth inductions:

- `refinedInductionPowerPullbackEquiv A`: the relative normalized induction of a representation
  \(A\) of the covered Levi of the flattened shape, restricted to the determinant-power subgroup
  \(N_0\) and pulled back along the central product map \(q:\hat N\to N_0\);
- `blockInductionPowerTensorEquiv hS τS`: the external tensor product of the restrictions to the
  \(N_i\) of the normalized block inductions of genuine representations \(\tau_{S,i}\).

This module identifies the two inducing subgroups. It writes both inducing actions as one
half-modulus character times a Levi action, inflated through one blockwise Levi projection. With
this form, an equivalence between powers of the two Levi actions induces an equivalence between
powers of the two representations of \(\hat N\).

## Two generic facts on smooth induction

- `Induction.smoothInducedPiEquiv P σ`: for a finite family \(\sigma_j\) of representations of a
  subgroup \(P\), smooth induction of the product representation `Clifford.piRepresentation σ` is
  equivalent to the product of the smooth inductions \(\mathrm{Ind}_P\sigma_j\). The map takes a
  function to its components. Conversely, a tuple of smooth functions is a smooth function with
  values in the product: it is invariant under the intersection (`Finset.inf`) of the open
  subgroups fixing the components.
- `Induction.smoothInducedTwistCompPiEquiv δ pr e`: let \(\delta:Q\to\mathbb C^\times\) be a character
  and \(pr:Q\to L\) a homomorphism. An equivalence \(e:X^k\cong Y^c\) of representations of \(L\)
  gives \((\mathrm{Ind}_Q(\delta\otimes X\circ pr))^k\cong(\mathrm{Ind}_Q(\delta\otimes Y\circ pr))^c\).
  The proof composes `smoothInducedPiEquiv`, `Clifford.equivComp`, `twistEquiv` and
  `Induction.smoothInducedEquiv`.

## Setting

As in the two modules above, fix a block shape \(B\) of \(r\) with a refinement \(S\), a cocycle
\(\sigma\) with local splitting data \(D\), \(n\neq0\) in \(F\), block cocycles \(\kappa_i\), a
determinant twist \((H,c)\), map data \(m\) identifying the block Levi cocycle with \(\sigma\),
local splitting data \(D_i\) of the block covers, \(0<\) `B.length`, and a faithful coefficient
character \(\varepsilon\). Write

- \(M\) = `leviPreimage B σ`, \(P'\) for the covered parabolic of the flattened shape
  `B.flatten S` intersected with \(M\), \(R\) = `refinedCoveredRadical` its unipotent radical in
  \(M\), and \(L\) for the covered Levi of `B.flatten S` inside \(M\).
  `refinedCoveredDecomposition` is the decomposition \(P'=LR\); its projection is \(P'\to L\).
- \(N_0\) = `coveredLeviPowerOpenSubgroup`, \(N_i\) = `powerFactorPreimage B n κ H c i`,
  \(\hat N=\prod_iN_i\). Write \(p\) = `coarsePowerProjection` \(:\hat N\to M\) and
  \(q\) = `coarsePowerQuotient` \(:\hat N\to N_0\) for its corestriction.
- For the \(i\)-th block cover \(G_i\): \(P_i=M_iU_i\) is the covered parabolic of the shape \(S_i\)
  (`kpParabolicTriple _ (Dᵢ i) hn (S i)`), with Levi \(M_i\) = `leviPreimage (S i) _`, unipotent
  radical \(U_i\) and half modulus \(\delta_i^{1/2}\) = `halfModulus` on \(M_i\).
- \(\hat Q\) = `blockPowerParabolic`, the tuples in \(\hat N\) with every coordinate in \(P_i\).
  `blockPowerInducing τS` is the external tensor product \(\beta\) of the normalized inducing actions
  of the \(P_i\) on \(\otimes_i\tau_{S,i}\).

## Definitions

- `blockPowerLevi`: the subgroup \(\hat L=\prod_i(M_i\cap N_i)\) of \(\hat N\).
- `blockPowerLeviCoordinates`: the homomorphism \(\hat L\to\prod_iM_i\) taking coordinates.
- `blockPowerParabolicCoordinate i`: the homomorphism \(\hat Q\to P_i\) taking the \(i\)-th
  coordinate.
- `blockPowerLeviProjection`: the blockwise Levi projection \(\lambda:\hat Q\to\hat L\), sending
  \(y\) to the tuple of the \(M_i\)-components of the \(y_i\in P_i=M_iU_i\). These components stay in
  \(N_i\) by `kpProjection_mem_powerFactorPreimage`.
- `blockPowerHalfModulus`: the character \(\hat\delta^{1/2}(w)=\prod_i\delta_i^{1/2}(w_i)\) of \(\hat L\).
- `blockPowerLeviQuotient`: the restriction \(q_L:\hat L\to\) `leviPreimage (B.flatten S) σ` of \(p\).
  It lands in the covered Levi of the flattened shape by `coarsePowerProjection_mem_refinedLevi`.

## Results

1. `refinedPowerParabolic_eq`: \(q^{-1}(P'\cap N_0)=\hat Q\). Membership of \(p(y)\) in the parabolic
   of the flattened shape is read on the block projections of \(p(y)\), which are the projections
   of the \(y_i\) (`coveredLeviBlockProjection_coarsePowerProjection`,
   `NestedInductionProof.mem_refinedParabolic_iff`).
2. `kpRadical_le_powerFactorPreimage i`: \(U_i\le N_i\). A unipotent matrix has determinant
   \(1=1^n\).
3. `kpProjection_mem_powerFactorPreimage i`: if \(x\in P_i\cap N_i\), its \(M_i\)-component is
   \(x u^{-1}\) with \(u\in U_i\le N_i\), so it lies in \(N_i\).
4. `blockPowerInducing_eq_twist τS`: \(\beta=\hat\delta^{1/2}\circ\lambda\,\otimes\,
   \big((\boxtimes_i\tau_{S,i})\circ\text{coordinates}\circ\lambda\big)\) as representations of
   \(\hat Q\) (`twist`). On a pure tensor, \(\beta(y)(\otimes_iv_i)=\otimes_i\delta_i^{1/2}(\lambda(y)_i)
   \tau_{S,i}(\lambda(y)_i)v_i\) (`blockPowerInducing_tprod`), and the scalars come out of the
   tensor product as their product (`MultilinearMap.map_smul_univ`).
5. `refinedDecomposition_projection_coarsePowerQuotient y hy hy'`: for \(y\in\hat Q\), the
   \(L\)-component of \(q(y)\in P'\) is \(p(\lambda(y))\). By
   `IsSemidirectDecomposition.projection_eq_iff` it suffices that
   \(p(\lambda(y))^{-1}p(y)=p(\lambda(y)^{-1}y)\) lies in \(R\). The tuple \(\lambda(y)^{-1}y\) has
   coordinates in the \(U_i\), and \(p\) maps \(\prod_iU_i\) into \(R\)
   (`map_coarsePowerProjection_refinedRadical`).
6. `closedHalfCharacter_coarsePowerProjection w`: for \(w\in\hat L\), the half modulus of \(R\) at
   \(p(w)\in L\) equals \(\hat\delta^{1/2}(w)\). This inverts the Library's product formula for the
   inverse half moduli, `refinedCoveredInverseHalfCharacter_blockCoverLift`.
7. `refinedPowerInducing_apply A y hy hy'`: let \(\alpha\) be the normalized inducing action of
   \(P'\) on \(A\), restricted to \(P'\cap N_0\) and pulled back along \(q\). Then
   \(\alpha(y)=\hat\delta^{1/2}(\lambda(y))\,A(q_L(\lambda(y)))\) for \(y\in\hat Q\). By definition
   \(\alpha(y)=\delta_{P'}^{1/2}(q(y))\,A(\mathrm{pr}_L\,q(y))\). The radical \(R\) is a union of
   compact subgroups (`refinedCoveredParabolicGeometry`), hence unimodular
   (`isUnimodularModulus_of_isLimitOfCompactSubgroups`). So \(\delta_{P'}^{1/2}\) is the half modulus
   of \(L\) composed with the projection (`closedHalfCharacter_eq_comp_projection`), and results 5
   and 6 finish the computation.
8. `refinedInductionPowerTwistEquiv A`: the relative normalized induction of \(A\)
   (`refinedCoveredInductionFunctor`), restricted to \(N_0\) and pulled back along \(q\), is
   equivalent to
   \[
   \mathrm{Ind}_{\hat Q}^{\hat N}\Big(\hat\delta^{1/2}\circ\lambda\,\otimes\,(A\circ q_L\circ\lambda)\Big).
   \]
   This composes `refinedInductionPowerPullbackEquiv A` with `Induction.smoothInducedCongr`, using
   results 1 and 7.
9. `blockInductionPowerTwistEquiv hS τS`: if every block has positive size, then
   \[
   \boxtimes_i\big(I_i|_{N_i}\big)\;\cong\;
   \mathrm{Ind}_{\hat Q}^{\hat N}\Big(\hat\delta^{1/2}\circ\lambda\,\otimes\,
   \big((\boxtimes_i\tau_{S,i})\circ\text{coordinates}\circ\lambda\big)\Big),
   \]
   where \(I_i\) = `(kpNormalizedInduction _ (Dᵢ i) hn ε (S i)).obj (τS i)`. This composes
   `blockInductionPowerTensorEquiv hS τS` with result 4.

Results 8 and 9 share the inducing subgroup \(\hat Q\), the character \(\hat\delta^{1/2}\circ\lambda\)
and the projection \(\lambda\). So `Induction.smoothInducedTwistCompPiEquiv` turns an equivalence
\((A\circ q_L)^k\cong\big((\boxtimes_i\tau_{S,i})\circ\text{coordinates}\big)^c\) of representations
of \(\hat L\) into an equivalence between the \(k\)-th power of the first representation of
\(\hat N\) and the \(c\)-th power of the second.

## Provenance

Kaplan–Lapid–Zou (*Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field*, Proposition 5.1) show that parabolic
induction commutes with the metaplectic tensor product, through equivalences of categories for
special pairs. This module is part of a different comparison, made directly on the
determinant-power subgroups. Its ingredients are standard: the Levi decomposition of a parabolic,
the triviality of the modulus character on a unipotent radical that is a union of compact
subgroups, multiplicativity of half moduli over the blocks, and compatibility of smooth induction
with finite products and twists.
