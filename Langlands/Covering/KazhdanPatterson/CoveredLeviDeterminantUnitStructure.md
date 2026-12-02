# The determinant-unit subgroup of a covered standard Levi of GL

Module `Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure`,
namespace `Langlands.KazhdanPatterson`.

For a central cover of \(\mathrm{GL}_r(F)\) by the `n`-th roots of unity, the
covered standard Levi `kpStandardLevi σ K` (written \(\widetilde M_K\)) is the
full preimage of the standard Levi
\(M_K\cong\prod_i\mathrm{GL}_{b_i}(F)\). Its subgroup
`kpLeviDeterminantUnit σ K` (written \(\widetilde H_K\), module
`Langlands.Covering.KazhdanPatterson.CoverHarishChandraStatement`) is the
preimage of the block tuples whose block determinants all have normalized
absolute value `1`.
`Langlands.Covering.KazhdanPatterson.CoverCuspidalSplittingProof` uses the
structural facts about \(\widetilde H_K\) for cuspidal exclusion from proper
normalized induction and quotient extraction at finite length. The
projection facts give the compact open subgroup used in
`Langlands.Covering.KazhdanPatterson.CoverHarishChandraForwardProof`.
The corresponding determinant-unit subgroup facts for linear groups
are in Bernstein–Zelevinsky (1976, §3.20 and the proof of 3.21) and Renard
(V.2.3). Kaplan–Szpruch (2023, §3, p. 4368) carry these over to finite
central extensions.

## Generic lemmas

- `pow_mul_eq_mul_pow_of_commutator_mem_center`: in a group, if the commutator
  `c = ⁅x, y⁆` is central and `c ^ n = 1`, then `x ^ n * y = y * x ^ n`. The
  proof shows `x ^ m * y = c ^ m * y * x ^ m` by induction on `m`.
- `nnrealUnits_eq_one_of_pow_eq_one`: a unit `x` of `ℝ≥0` with `x ^ m = 1`
  for some `m ≠ 0` is `1` (`pow_eq_one_iff_of_nonneg`).
- `isLimitOfCompactSubgroups_of_continuousMulEquiv`: the property
  `Jacquet.Localization.IsLimitOfCompactSubgroups` (every compact subset lies
  in a compact subgroup) transfers along an isomorphism of topological groups
  `U₁ ≃ₜ* U₂` between subgroups. The image of a compact subgroup under the
  isomorphism is again a compact subgroup.

## Block facts (no topology)

Variables: a field `F`, `σ : CentralTwoCocycle (GeneralLinear r F)
(rootsOfUnity n F)` and a block shape `B : BlockShape r`. Here
`leviPreimage B σ` is the preimage of the block-diagonal subgroup, and
`coveredLeviBlockProjection B σ` maps it to the tuple of blocks `B.Levi F`.

- `coveredLeviBlockProjection_surjective`: every tuple of blocks lifts.
- `coveredLeviBlockProjection_eq_one_iff`: the blocks of `x` are trivial iff
  `projection σ x = 1`.
- `pow_mem_center_of_coveredLeviBlockProjection_mem_center`: if the blocks of
  `z` form a central element of `B.Levi F`, then `z ^ n` is central in
  `leviPreimage B σ`. The commutator of `z` with any `y` lies in the kernel of
  the projection, which is central and has exponent `n`
  (`CentralTwoCocycle.ker_projection_le_center`,
  `CentralTwoCocycle.ker_projection_pow`). Then
  `pow_mul_eq_mul_pow_of_commutator_mem_center` applies.
- `ord_determinant_scalar_uniformizer_zpow`: for `T : LocalFieldData F`, the
  determinant of the scalar `m × m` matrix \(\varpi^k\) has normalized order
  `m * k`.
- `determinantUnit_comap_sup_center_finiteIndex` (for `T : LocalFieldData F`
  and `n ≠ 0`): the preimage in `leviPreimage B σ` of
  `AllField.CuspidalSupport.determinantUnitSubgroup T B`, joined with the
  center of `leviPreimage B σ`, has finite index. The proof considers the
  homomorphism `φ` to the finite group \(\prod_i \mathbb Z/(n b_i)\) that sends
  an element to the orders of its block determinants, reduced modulo
  \(n b_i\). Let `g` be in the kernel of `φ`, with order of the `i`-th block
  determinant equal to \(n b_i k_i\). Lift the blockwise scalar matrix
  \((\varpi^{k_i})_i\) to some `z`. Then \(z^n\) is central by the previous
  lemma. The block determinants of \(z^n\) have orders \(n b_i k_i\)
  (`ord_determinant_scalar_uniformizer_zpow`), so \(g z^{-n}\) lies in the
  preimage. Hence the kernel of `φ` lies in the join, and the join has finite
  index.
- `determinant_diagonalLevi`: for `a : Fin r → Fˣ`, the `i`-th block of
  `B.diagonalLevi F a` has determinant \(\prod_j a(\mathrm{index}\,i\,j)\). The
  block is the diagonal matrix with these entries
  (`BlockShape.singletons_blockScalar_apply`, `Matrix.det_diagonal`).

## Facts on the cover

Variables: a nonarchimedean local field `F` and `σ` as above. Where a topology
is used, `D : LocalSplitData (projection σ)`, and `σ.Extension` carries
`D.topology`.

- `finite_ker_projection` (for `(n : F) ≠ 0`): the kernel of the projection is
  finite. It is the image of the finite group of `n`-th roots of unity
  (`CentralTwoCocycle.kernelCoefficient`, `inl_kernelCoefficient`).
- `isProperMap_projection` (for `(n : F) ≠ 0`) proves properness.
  The projection is a continuous open surjection, hence a quotient map. The
  saturation of a closed set is the finite union of its translates by the
  kernel, so the projection is closed. Its fibres are compact because each
  is a translate of the finite kernel.
- `sigmaCompactSpace_extension` (for `(n : F) ≠ 0`) takes the preimages of
  a compact exhaustion of \(\mathrm{GL}_r(F)\)
  (`LocalFieldTopology.generalLinear_sigmaCompactSpace`) to obtain a compact
  exhaustion of the cover.
- `continuous_coveredLeviBlockProjection` composes the restriction of the
  cover projection with the continuous inverse to the block embedding
  onto its image.
- `isCompact_preimage_coveredLeviBlockProjection` (for `(n : F) ≠ 0`)
  proves compactness of the inverse image of a compact set of block tuples.
  Embed the tuples in the full linear group, take their preimage under the
  proper cover projection, then restrict to the closed covered Levi.
- `isOpen_kpLeviDeterminantUnit`: \(\widetilde H_K\) is open in
  \(\widetilde M_K\). The block projection is continuous, and
  `AllField.CuspidalSupport.isOpen_determinantUnitSubgroup` shows that the
  determinant-unit subgroup is open.
- `kpLeviDeterminantUnit_normal` (instance): \(\widetilde H_K\) is normal, as
  the preimage of a normal subgroup.
- `kpLeviDeterminantUnit_sup_center_finiteIndex` (for `(n : F) ≠ 0`):
  \(\widetilde H_K\) together with the center of \(\widetilde M_K\) has finite
  index. This is `determinantUnit_comap_sup_center_finiteIndex` for the block
  shape `kpRootShape r K` and `LocalFieldData.ofInstances F`.
- `le_kpLeviDeterminantUnit_of_isCompact`: every compact subgroup `C` of
  \(\widetilde M_K\) lies in \(\widetilde H_K\). The subgroup
  \(C\cap\widetilde H_K\) is open in the compact group `C`, so it has finite
  index `m` (`Subgroup.quotient_finite_of_isOpen`). By normality,
  \(c^m\in\widetilde H_K\) for each \(c\in C\)
  (`Subgroup.pow_relIndex_mem`). Each block determinant norm of `c` is then a
  positive real with `m`-th power `1`, hence `1`.
- `exists_mul_mem_kpLeviDeterminantUnit`: for any `J`, every
  \(g\in\widetilde M_K\) is a product `p * x` with
  \(p\in\widetilde M_J\cap\widetilde M_K\) and \(x\in\widetilde H_K\).
  Here `p` is a lift of a diagonal matrix. In the first coordinate of the
  `i`-th block of `M_K`, the diagonal entry is the determinant of the `i`-th
  block of `g`; all other entries are `1`. A lift of a diagonal matrix lies in
  every covered standard Levi (`BlockShape.leviEmbedding_diagonalLevi`). By
  `determinant_diagonalLevi`, `p` and `g` have the same block determinants, so
  \(p^{-1}g\in\widetilde H_K\).
- `isLimitOfCompactSubgroups_kpStandardUnipotent` (for `(n : F) ≠ 0`): the
  lifted unipotent radical `kpStandardUnipotent σ D hn J` is a union of compact
  subgroups. The canonical splitting gives an isomorphism of topological groups
  `radicalLiftContinuousEquiv` with the unipotent radical of
  \(\mathrm{GL}_r(F)\). That radical is a closed subgroup of the upper unipotent
  group, which is a union of compact subgroups
  (`AllField.GeneralLinear.upperUnipotent_isLimitOfCompactSubgroups`,
  `Aubert.General.IntegralIdentification.isLimitOfCompactSubgroups_of_le`).
- `kpStandardUnipotent_subgroupOf_le_kpLeviDeterminantUnit` (for
  `(n : F) ≠ 0`): \(\widetilde U_J\cap\widetilde M_K\le\widetilde H_K\). Each
  element lies in a compact subgroup of \(\widetilde U_J\cap\widetilde M_K\)
  (`Aubert.General.isLimitOfCompactSubgroups_subgroupOf`, because
  \(\widetilde M_K\) is closed). The image of that subgroup in
  \(\widetilde M_K\) is a compact subgroup, so it lies in \(\widetilde H_K\).

## Sources

- I. N. Bernshtein and A. V. Zelevinskii, *Representations of the group
  GL(n,F) where F is a non-Archimedean local field*, Russian Math. Surveys
  31:3 (1976), 1–68 (literature id
  `bernstein-zelevinsky-1976-representations-gln`), §3.20 and the proof of
  Theorem 3.21.
- D. Renard, *Représentations des groupes réductifs p-adiques*, version of
  9 July 2026 (literature id
  `renard-2026-representations-groupes-reductifs-padiques`), V.2.3.
- E. Kaplan and D. Szpruch, *A note on the representation theory of central
  extensions of reductive p-adic groups*, Comm. Algebra 51 (2023), 4363–4371
  (literature id `kaplan-szpruch-2023-central-extensions`), §3, printed
  p. 4368.
