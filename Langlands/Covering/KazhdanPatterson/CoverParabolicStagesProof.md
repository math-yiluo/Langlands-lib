# Transitivity of normalized parabolic functors between covered standard Levis

Module `Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof`, namespaces
`Langlands.Aubert.General.LeviStages` and `Langlands.KazhdanPatterson`.

## Mathematical content

Let `F` be a nonarchimedean local field, `σ` a central two-cocycle on `GL_r(F)` with values in
`μ_n(F)`, with `n ≠ 0` in `F`, and give the cover `σ.Extension` the topology of an open local
splitting `D`. For sets of simple roots `I ⊆ J ⊆ K` let `M̃_I ≤ M̃_J ≤ M̃_K` be the covered
standard Levis (`kpStandardLevi`). The stage comparisons have the following form.

- `r^J_I ∘ r^K_J ≅ r^K_I` (`kpLeviJacquet hJK ⋙ kpLeviJacquet hIJ ≅ kpLeviJacquet (hIJ.trans hJK)`).
- `i^K_J ∘ i^J_I ≅ i^K_I` (`kpLeviInduction hIJ ⋙ kpLeviInduction hJK ≅ kpLeviInduction (hIJ.trans hJK)`).

Bernstein and Zelevinsky deduce these comparisons for linear reductive groups from
induction and coinvariants for an \(l\)-group in Proposition 2.3(c) of
*Induced representations of reductive p-adic groups. I*, Ann. Sci. ÉNS (4) 10 (1977),
printed p. 446 (PDF p. 7, `bernstein-zelevinsky-1977-induced-i`). Kaplan and Szpruch
state transitivity for covers in §3 of *A note on the representation theory of central
extensions of reductive p-adic groups*, Comm. Algebra 51 (2023), printed p. 4368
(PDF p. 7, `kaplan-szpruch-2023-central-extensions`).

## Declarations

`kpLeviParabolicStages` proves `KPLeviParabolicStagesStatement.{u}`. It applies
`kpLeviParabolicStages_of_geometry` to `kpLeviParabolicGeometry` from
`Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof`.

`kpLeviParabolicStages_of_geometry` proves
`KPLeviParabolicGeometryStatement.{u} → KPLeviParabolicStagesStatement.{u}`. It uses only the
compact-subgroup limit property for each lifted radical `Ũ_I ∩ M̃_K` and the continuity
of each Levi projection `P̃_I ∩ M̃_K → M̃_I ∩ M̃_K` of
`kpStandard_isSemidirectDecomposition_of_subset`. The compact-subgroup limit property
means that every compact subset is contained in a compact subgroup.

`kpLeviParabolicStages_of_parts` specializes the reduction to fixed cover data
`F, r, n, σ, D, hn` and a chain of inclusions. Its two geometric hypotheses range over
all pairs of nested root subsets for that cover.

- `LeviStages.pullbackPairIso` identifies the composite pullback functors `f^* ⋙ e^*`
  and `f'^* ⋙ e'^*` when `f ∘ e = f' ∘ e'` pointwise. Its components are identity
  linear maps intertwining the equal pulled-back actions.
- `LeviStages.radical_product` proves the set product
  `U_I ∩ M_K = ((M_J ∩ M_K) ∩ (U_I ∩ M_K)) · (U_J ∩ M_K)` inside `M_K` from
  `P_J = M_J ⋉ U_J`, `U_J ≤ U_I ≤ P_J` and `M_J ≤ M_K`. Write `x = m · (m⁻¹ x)`
  for `x ∈ U_I ∩ M_K`, where `m` is its `P_J`-Levi component. The factor `m⁻¹ x`
  lies in `U_J`, so `m = x (m⁻¹ x)⁻¹` lies in `U_I`. Since `m ∈ M_J ≤ M_K`, both
  factors lie in `M_K`, and the reverse inclusion follows from `U_J ≤ U_I`.
- `LeviStages.leviStages` proves transitivity in a second countable, locally compact,
  nonarchimedean group `G` with closed subgroups `M_K, M_J, U_I, U_J`, `M_I ≤ M_J ≤ M_K`,
  `P_I ≤ P_J`, `U_J ≤ U_I ≤ P_I`, `P_J = M_J ⋉ U_J`, the three Levi-in-Levi decompositions
  `P_I ∩ M_K = M_I ⋉ (U_I ∩ M_K)`, `P_J ∩ M_K = M_J ⋉ (U_J ∩ M_K)`,
  `P_I ∩ M_J = M_I ⋉ (U_I ∩ M_J)`, continuity of the Levi projection for `P_J ∩ M_K`,
  and the compact-subgroup limit property for `U_I ∩ M_K` and `U_J ∩ M_K`. The conclusions
  use `leviNormalizedJacquetFunctor` and `leviNormalizedInductionFunctor` from
  `Langlands.Representation.Aubert.General.Parabolic` in representation universe `u`.
- `LocalSplitData.secondCountableTopology` from `LocalSplitSecondCountable` proves second countability of the topology
  of an open local splitting of a surjection `π : E → G` onto a second countable
  topological group when the kernel is countable.

## Proof

The ambient group for `leviStages` is `M_K`, which is locally compact by closedness and
second countable as a subspace. The decomposition of `P_I ∩ M_K` restricted to `M_J ∩ M_K`
comes from `IsSemidirectDecomposition.subgroupOf_of_levi_le`. The radical product
identity and continuity of the outer Levi projection give `NestedParabolic.modulus_product`,
from which `NestedParabolic.halfCharacterProduct` derives the product of the positive
square roots used in normalized induction. The radicals `U_I ∩ M_K` and `U_J ∩ M_K` are
unimodular by `isUnimodularModulus_of_isLimitOfCompactSubgroups`. The inner radical
`(U_I ∩ M_K) ∩ (M_J ∩ M_K)` is a limit of compact subgroups by
`isLimitOfCompactSubgroups_subgroupOf`. Then `NestedInduction.iso` gives normalized
induction in stages through `M_J ∩ M_K`, and `NestedParabolic.jacquetIso` gives
normalized Jacquet restriction through the same intermediate Levi using the modulus
product and the inner radical's compact-subgroup limit property.

The topological group isomorphism `M_J ∩ M_K ≃ₜ* M_J` from `subgroupOfContinuousEquiv`
identifies the parabolics, Levis and radicals in the two presentations of the inner
functors. Membership corresponds by definition, so `GroupTransport.inductionIso`
along this isomorphism and `GroupTransport.jacquetIso` along its inverse compare the
inner functors up to pullback. The remaining compositions of pullbacks along the
identifications of `M_I` with `M_I ∩ M_J`, `M_I ∩ M_K` and
`(M_I ∩ M_K) ∩ (M_J ∩ M_K)` are isomorphic by `pullbackPairIso` because the composite
maps agree on underlying elements. Whiskering and composing these natural
isomorphisms gives the two conclusions.

Let `S` be a countable dense subset of `G` and choose
preimages `s(g)` of its elements. For `x ∈ E`, the open set `π(x) · base` meets `S` in some
`g = π(x) b`. Then `k = s(g)⁻¹ x lift(b⁻¹)⁻¹` lies in the kernel and
`x = s(g) k lift(b⁻¹)`. So `E` is the union of the countably many open sets
`s(g) k · lift(base)`, each homeomorphic to the second countable open subgroup `base` because
`lift` is an open embedding. `TopologicalSpace.secondCountableTopology_of_countable_cover`
gives second countability of `E`.

The cover specialization `kpLeviParabolicStages_of_parts` applies `leviStages` in `σ.Extension` with the
instances `D.locallyCompactSpace` and `D.nonarchimedeanGroup` used in the definitions of
`kpLeviJacquet` and `kpLeviInduction`, so that its conclusions are literally the two
isomorphisms of the statement. `P_X, M_X, U_X` are `kpStandardParabolic`, `kpStandardLevi`
and `kpStandardUnipotent`. Closedness is `kpStandardLevi_isClosed` and
`kpStandardUnipotent_isClosed`. The inclusions come from `kpStandardLevi_mono`,
`kpStandardParabolic_mono`, `kpStandardUnipotent_anti` and the radical inclusion of
`kpStandard_isSemidirectDecomposition`. The decompositions come from
`kpStandard_isSemidirectDecomposition` and `kpStandard_isSemidirectDecomposition_of_subset`.
Second countability of `GL_r(F)` is `LocalFieldTopology.generalLinear_secondCountableTopology`.
The kernel of the projection is the range of `NormalizedTwoCocycle.Extension.inl`
(`range_inl_eq_ker_projection`), the image of the finite group `μ_n(F)` (`n ≠ 0` because
`(n : F) ≠ 0`), so `LocalSplitData.secondCountableTopology` applies.
