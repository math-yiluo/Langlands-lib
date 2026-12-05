# Powers of the relative induction and of the block inductions on the power subgroups

This module combines two earlier results. The first, from
`Langlands.Covering.KazhdanPatterson.KPRefinedPowerCoinduction`, is an equivalence between
powers of two representations of a group of power tuples. The second, from
`Langlands.Covering.KazhdanPatterson.KPPowerInducingComparison`, writes two representations of a
product of determinant-power subgroups as smooth inductions. Together they give an equivalence
between a power of the relative normalized induction of a metaplectic tensor product and a
power of the external tensor product of normalized block inductions, both restricted to
determinant-power subgroups.

## Setting

Fix the Kazhdan–Patterson type covers `G s` (the cocycles `K s` twisted by `determinantTwist H c`),
a block shape \(B\) of \(r\) with a refinement \(S\) and the flattened shape \(C\) = `B.flatten S`,
and map data `m` identifying the block Levi cocycle of \(B\) with the cocycle of \(G_r\). Write

- \(M_i\) for the covered Levi of the shape \(S_i\) in the cover of \(GL_{B_i}\);
- \(Q\) for the power tuples: the tuples of \(\prod_i M_i\) whose coordinates lie in the
  determinant-power preimages \(N_i\) = `powerFactorPreimage B n κ H c i`;
- \(\varphi\) = `fineLeviPowerMap` \(:Q\to L\), with \(L\) the covered Levi of \(C\), and \(Z\) the
  ambient centre in \(L\) (`coveredLeviAmbientCenter`);
- \(\hat N=\prod_iN_i\), \(N_0\) = `coveredLeviPowerOpenSubgroup B n σ hn (D r)` and
  \(q\) = `coarsePowerQuotient` \(:\hat N\to N_0\);
- \(\hat L\) = `blockPowerLevi`, the tuples of \(\hat N\) whose coordinates lie in the \(M_i\).

## Definition

`blockPowerLeviToRefinedPower : blockPowerLevi B S κ H c →* Q` keeps the coordinates of a tuple of
\(\hat L\) and regards it as an element of \(Q\). The membership in the determinant-power subgroup
is `mem_blockCoverPowerSubgroup_iff`.

## Results

1. `fineLeviPowerMap_comp_blockPowerLeviToRefinedPower`: \(\varphi\) composed with
   `blockPowerLeviToRefinedPower` is `blockPowerLeviQuotient`. Both send a tuple to the lift
   `blockCoverLift` of its coordinates, so the equality holds by definition.
2. `exists_refinedInduction_piEquiv_blockInduction`: assume the hypotheses of
   `exists_piRepresentation_equiv_metaplecticTensor_comp`. These are trivial comparison cochains,
   irreducible fine-block representations `α k`, a metaplectic tensor product `τB` of the
   `α k` with central character \(\omega\), and refined Levi representations `τS i` that are
   metaplectic tensor products of the same blocks grouped along \(S\). The compatibility of
   central characters is given as `RefinedPowerCentralCompatible`. Let \(R\) be the relative
   normalized induction `(refinedCoveredInductionFunctor B S σ (D r) hn).obj τB.obj`, and \(I_i\)
   the normalized induction of `τS i` in \(G_{B_i}\). Then there is \(k>0\) with
   \[
   \big(q^*(R|_{N_0})\big)^k\;\cong\;\Big(\boxtimes_i\,I_i|_{N_i}\Big)^{[L:Z\varphi(Q)]}
   \]
   as representations of \(\hat N\), the powers being `Clifford.piRepresentation` over `Fin k`
   and over `Fin [L : Z ⊔ φ(Q)]`.

## Proof of result 2

`exists_piRepresentation_equiv_metaplecticTensor_comp` gives \(k\) and an equivalence
\((\tau_B\circ\varphi)^k\cong(\boxtimes_i\tau_{S,i}|_Q)^{c}\) of representations of \(Q\), with
\(c=[L:Z\varphi(Q)]\). `Clifford.equivComp` pulls it back along
`blockPowerLeviToRefinedPower`. By result 1 and the definition of the coordinates, the pullback is
an equivalence \((\tau_B\circ q_L)^k\cong\big((\boxtimes_i\tau_{S,i})\circ\text{coordinates}\big)^c\)
of representations of \(\hat L\), where \(q_L\) = `blockPowerLeviQuotient`.

`Induction.smoothInducedTwistCompPiEquiv`, with the half-modulus character
`blockPowerHalfModulus` and the projection `blockPowerLeviProjection`, induces this equivalence
from `blockPowerParabolic`. On each copy, `refinedInductionPowerTwistEquiv` identifies the
first induced representation with \(q^*(R|_{N_0})\). On each copy, the inverse of
`blockInductionPowerTwistEquiv` (with the positivity `B.positive` of the block sizes) identifies
the second with \(\boxtimes_iI_i|_{N_i}\). `Clifford.piRepresentationCongr` applies these
identifications copywise.

If \(k\) were \(0\), the product of \(c\) copies of \(\boxtimes_i\tau_{S,i}\) would be equivalent to
the zero space. But \(c\neq0\), since \(Z\varphi(Q)\) has finite index
(`finiteIndex_sup_range_fineLeviPowerMap`). Also \(\boxtimes_i\tau_{S,i}\) is nonzero, being
irreducible (`isIrreducible_refinedExternal`). So \(k>0\).

## Provenance

Kaplan–Lapid–Zou (*Classification of irreducible representations of metaplectic covers of the
general linear group over a non-archimedean local field*, Represent. Theory 27 (2023),
Proposition 5.1 and Proposition 5.2(4)) prove that parabolic induction is compatible with
metaplectic tensor products. This module is an internal step of the Library's proof of their
Proposition 5.2(4). The proof compares representations on determinant-power subgroups, in the
manner of Mezo's construction of metaplectic tensor products (Pacific J. Math. 215 (2004), §4).
The statement is not in the literature in this form.
