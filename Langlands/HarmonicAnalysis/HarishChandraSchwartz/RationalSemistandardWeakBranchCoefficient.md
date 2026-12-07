# The compact coefficient of a weak Jacquet branch

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeakBranchCoefficient`.

In the branch argument of Waldspurger's Proposition V.1.1 the weak coefficient
is a sum, over the Jacquet branches, of coefficients obtained by pairing the
compact restriction of an induced vector with a dual vector produced by a
continued standard operator. In VI.4.1(ii), formula (6), each such term is
written as an integrand built from the conjugated inducing representation of a
Weyl element. This module proves that the two descriptions agree term by term:
the branch coefficient used in
`dynamicWeakCoefficientTensor_eq_sum_of_forwardContinuations` (module
`RationalDynamicWeakForwardExpansion`), at a Levi point and after right
translation by a point `x` of `G(F)`, equals `oppositeIntegrand` (module
`RationalSemistandardWavePacketWeakIntertwiningInputs`) of any actual fibre
vector with the same coefficient.

## Right translation in the compact picture

Section `Translate` (namespace `Langlands.Plancherel.RationalDynamicSource`)
works with a cocharacter `χ`, a compact open `K` with `G(F) = P(χ) K`, a
representation `A` of the Levi, an unramified twist `z`, and an equivalence `E`
of a smooth representation `π` of `G(F)` with the normalized induction of the
twist of `A` by `z`. `compactCellCoefficientPicture` (module
`RationalDynamicWeakJacquetCompactEval`) sends an ambient coefficient tensor of
`π` to the compact tensor of the two compact pictures.

- `compactCellCoefficientPicture_tmul`, `compactCell_evalOne`,
  `compactCell_extensionEval` and `compactCell_eval_translate` are the
  evaluations on pure tensors: the compact picture of `v ⊗ ℓ` is the pair of
  compact pictures; evaluation at the identity of the compact picture of an
  induced vector is evaluation of the vector at the identity; the extension at
  `z` of the compact picture, evaluated at `x`, is evaluation of the vector at
  `x`; and evaluation at the identity of a right translate by `x` is evaluation
  at `x`.
- `compactCellCoefficientPicture_translate`: for any linear map `Q` on the dual
  compact sections, applying evaluation at the identity on the primal factor
  and `Q` on the dual factor to the compact picture of the right translate of
  `w` by `x` gives the same tensor as applying `dynamicCompactExtensionEval` at
  `x` and `Q` to the compact picture of `w`. The proof checks pure tensors
  (`compactCellCoefficientPicture_translate_tmul`) and extends by
  `TensorProduct.ext'` on the composite linear maps.
- `compactCellCoefficientPicture_eq_of_fiberCoefficient`: when the normalized
  induction is irreducible, a compact tensor whose Levi coefficient
  (`compactFiberCoefficient`, module `CommonLeviCompactEvaluation`) is the
  ambient coefficient of `w` is the compact picture of `w`
  (`compactCellCoefficientPicture_eq_of_coefficient`).

## The Weyl summand integrand in the compact picture

Section `ActualIntegrand` reads `oppositeIntegrand χ hG K hK P P' hδ A z w m x`
in the fixed compact picture of the parabolic presentation `P`.
`oppositeIntegrand_factors` shows that, after the comparison of the coefficient
fibre with the induced tensor product and `compactTensorEquiv`, its two factors
are the extension of the primal compact section evaluated at `x` and the dual
compact section sent through `compactOperatorAt` at `z⁻¹` and evaluated at the
identity. Hence (`oppositeIntegrand_compact`)
`oppositeIntegrand … w m x` is the coefficient of `A` at `m` of the image of
`compactTensorEquiv … w` under these two maps. For a unitary parameter and a Levi
normalization `N`, `compactFiberCoefficient_compactTensorEquiv` identifies the
Levi coefficient of `compactTensorEquiv … u` with
`ActualConjugateLeviCoherence.coefficientMap` of `u`.

## Pairing-preserving identifications

`SmoothRep.pullbackEquivOfEq` identifies the pullbacks of a representation along two equal
isomorphisms by the identity map, and `preservesPairing_pullbackEquivOfEq`
shows that, together with a dual identification that preserves evaluation, it
satisfies `PreservesPairing`. `IntertwinesAlong.of_comp` is the composite form of
`IntertwinesAlong.of_factor`: if `g`, `g'` are intertwined along `R₂` and
`T ∘ R = R₂ ∘ T₀` as linear maps, then `g ∘ T₀` and `g' ∘ T` are intertwined
along `R`.

## The comparison for a general branch

Section `GenericBranch` fixes two cocharacters `χ`, `ξ` with the same
centralizer, a cocharacter `ψ` with that centralizer whose parabolic and radical
equal those of `ξ`, a representation `A` of the Levi of `χ` with a unitary
twist `z` of trivial unramified character, a representation `B` of the Levi of
`ξ`, an equivalence `E_b` of the pullback of `A` with `B` and an equivalence
`e_B` of the dual pullback with the smooth dual of `B`. The primal and dual
coordinate changes are `compactPictureEqualPairReindex` (module
`DynamicCommonLeviContinuationReindex`).

`genericBranch_coefficient_eq` is the comparison. Assume that `E_b`, `e_B`
preserve the pairing, that the normalized induction of `B` at the trivial twist
is irreducible, that a dual operator `Q` on the branch compact sections and a
dual operator `D` on the compact sections of `A` are intertwined by `e_B` along
the dual coordinate change, and that the compact tensor of an actual fibre
vector `u` has the Levi coefficient of the ambient tensor `w`. Then the
coefficient of `B` at `m` of the branch compact picture of the right translate
of `w` by `x`, paired through evaluation at the identity and `Q`, equals the
coefficient of `A` at the matching Levi point of the compact tensor of `u`,
paired through the extension at `x` and `D`. It is assembled from:

1. `genericBranch_fiberCoefficient_reindex` and `genericBranch_fiberCoefficient`:
   the Levi coefficient is unchanged by the coordinate change
   (`compactFiberCoefficient_equalPairReindex`), so the transported compact
   tensor of `u` has the coefficient of `w`;
2. `genericBranch_compactPicture_eq`: by irreducibility the branch compact
   picture of `w` is that transported tensor;
3. `genericBranch_translate`: right translation by `x` becomes the extension at
   `x` (`compactCellCoefficientPicture_translate`);
4. `genericBranch_extension_intertwines` and `genericBranch_coefficient_map`:
   the extension at `x` is intertwined along the primal coordinate change, and
   `coefficientTensorMap_map_of_preservesPairing` moves the coefficient back to
   `A`;
5. `genericBranch_coefficient_of_steps` chains these identities.

`genericBranch_oppositeIntegrand`, `genericBranch_compactFiberCoefficient`,
`genericBranch_unitaryTwist_admissible` and `genericBranch_leviChange_eq`
restate `oppositeIntegrand_compact`, `compactFiberCoefficient_compactTensorEquiv`,
the admissibility of unitary twists of a normalized representation, and the
matching of Levi points under `leviChange`, with the instances of this section.

Section `GenericForward` concerns a forward continuation `p₂` equal to the
transport `compactContinuationEqualPairReindex` of a continuation `p`.
`genericForward_regular` and `genericForward_comp` restate
`compactContinuationEqualPairReindex_regular` and
`compactContinuationEqualPairReindex_comp` for `p₂`. `genericForward_intertwinesAlong`
shows that, at a regular parameter, evaluation at the identity after `p₂` is
intertwined along the dual coordinate change with any operator that agrees with
evaluation at the identity after `p` at the transported parameter.

## The weak Jacquet branch

Section `BranchCoefficient` specializes to a component `t`, an index `q`, a lift
`n` of a Weyl class and a representative `A`, with `B_g` the conjugated inducing
representation on the Levi of `χ_g`, `B = weakJacquetBranch C n A` on the Levi of
the opposite cocharacter `ξ`, `P̄'` the opposite parabolic and `P'` the target
parabolic.

- `weakBranch_preservesPairing`: the change of Levi and
  `weakJacquetBranchDualEquiv` preserve the pairing.
- `weakBranch_trivialTransport`: the unitary parameter of the trivial conjugate
  parameter has trivial unramified character.
- `branchForward` transports a continuation `p₀` of the dual compact standard
  operator from `P̄'` to `P'` on the contragredient of `B_g` to a forward
  continuation on the contragredient of `B`; its body is that of
  `weakBranchForward` (module `RationalSemistandardWeakBranchContinuation`).
  `branchForward_regular_one` transfers regularity at the trivial parameter to
  the inverse trivial parameter of the branch.
- `weakBranch_dualIntertwines`: evaluation at the identity after
  `branchForward` at the inverse trivial parameter is intertwined along the
  dual coordinate change with the operator `compactOperatorAt` at `z⁻¹`
  followed by evaluation at the identity, the dual operator of the Weyl summand.
  It uses `weakBranchOriginal_operatorAt` and `genericForward_intertwinesAlong`.
- `weakBranch_irreducible`: a normalized induction of the trivial twist of `B`
  equivalent to the induced representation of a normalizer-regular
  representative is irreducible.
- `weakBranchCoefficient_eq_levi` applies `genericBranch_coefficient_eq` to
  these data, and `weakBranchCoefficient_eq_oppositeIntegrand` rewrites its right
  side by `genericBranch_leviChange_eq` and `genericBranch_oppositeIntegrand`:
  for a normalizer-regular representative, a continuation regular at the trivial
  parameter, and an actual fibre vector `u` whose coefficient
  (`ActualConjugateLeviCoherence.coefficientMap`) is the ambient coefficient of
  `w`, the branch coefficient of the right translate of `w` by `x` at a Levi
  point `m_ξ` of `ξ` equals `oppositeIntegrand χ_g hG K hK P̄' P' hδ B_g z u m_χ x`
  whenever `m_ξ` and `m_χ` are the same point of `G(F)`.

## Formalization notes

The several modules combined here were compiled with different local instance
lists for the topologies and measures on the dynamic subgroups. Statements that
compare terms elaborated with different instance lists at a concrete branch
representation make Lean's kernel unfold the representation. The comparison is
therefore proved at the level of variables (sections `GenericBranch` and
`GenericForward`), stated as equalities of linear maps where possible, and
then instantiated; the final steps use `kexact` (module
`Langlands.Tactic.KernelCongr`), which checks a definitional equality of
statements by explicit congruence.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, Proposition
V.1.1 (printed pp. 289–292) and VI.4.1(ii), formula (6) (printed pp. 309–310);
literature id `waldspurger-2003-plancherel`.
