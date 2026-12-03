# The mass of the test support for the auxiliary parabolics

This module computes the Haar mass of the set `(P₊ ∩ K) Q` of a compact open subgroup `K`,
where `P₊ = P(aux(α, β))` is the auxiliary parabolic of the outer cocharacter `α` and `Q ≤ K`
is an outer test subgroup. The mass is the product of three factors: the inverse gamma
constant of `α`, the quotient mass `q` of the test orbit of `Q` for the auxiliary radicals,
and the mass of `K ∩ P₊ Q` for a probability measure on a group mapped into `K ∩ P(α)`.
The module also shows that the points of the Levi subgroup `M(α)` in `P₊ Q` are those of
`(P₊ ∩ M(α))(Q ∩ M(α))`; when the group is mapped into `K ∩ M(α)`, this identifies the last
factor with the mass of a set defined inside the Levi subgroup.

Notation as in `RationalWeakExpansionAuxiliaryOuterCell`: for a cocharacter `γ`,
`P(γ) = M(γ)U(γ)` is its parabolic, Levi subgroup and unipotent radical on rational points;
`ψ₊ = aux(α, β)` and `ψ₋ = aux(-α, β)` are the auxiliary cocharacters
(`auxiliaryCocharacter`). The rational points `G(F)` carry `rationalPointTopology` and the
Borel σ-algebra.

## Source

The computation is derived, not taken from the source. It serves a test-vector computation
of the constants in formulas (3) and (4) of Waldspurger, *La formule de Plancherel pour les
groupes p-adiques d'après Harish-Chandra* (2003), Proposition V.1.1
(`waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`). In the proof of (4)
(printed p. 292, one-based PDF p. 58), for a function supported on `P'(Ū' ∩ K)`, the integral
over `P' \ G` is `γ(G|M')⁻¹` times the integral over `Ū'`. Here `P' = P(α)` and `Ū' = U(-α)`,
and that step enters through `RationalDynamicSource.compactOppositeCellIntegral` (module
`RationalSourceCompactCellPairing`), a compact form of it with the constant
`RationalDynamicSource.gammaReal`.

## Results

For subgroups of a group `G`:

- `IsSemidirectDecomposition.levi_mem_mul_iff` (**Levi points of `P Q`**): let
  `P_b = M_b ⋉ U_b` be a semidirect decomposition, `P` a subgroup with `U_b ≤ P ≤ P_b`, and
  `Q` a subgroup such that the `M_b`-component of every point of `Q ∩ P_b` lies in `Q`. Then a
  point `m ∈ M_b` lies in `P Q` exactly when it lies in `(P ∩ M_b)(Q ∩ M_b)`. Proof: if
  `m = p k`, then `k = p⁻¹ m ∈ P_b`; projecting to `M_b` gives `m = m_p m_k` with `m_p` and
  `m_k` the components of `p` and `k`. Here `m_k ∈ Q` by hypothesis, and
  `m_p = p (m_p⁻¹ p)⁻¹ ∈ P` because `m_p⁻¹ p ∈ U_b ≤ P`. The converse is immediate.

For subgroups of a topological group `G`:

- `Plancherel.image_compactTestSupport`: for open subgroups `Q ≤ K` and a subgroup `P`, the
  subset `compactTestSupport P K (Q ∩ K)` of `K`, which is `(P ∩ K) Q` (module
  `CompactPictureTestPairing`), has image `compactCellSet K P Q = K ∩ P Q` in `G` (module
  `CompactTestSupportMass`).
- `Plancherel.isOpen_compactCellSet`: `K ∩ P Q` is open for open subgroups `K` and `Q`.
- `Plancherel.measure_compactTestSupport`: for `K` compact open and `Q ≤ K` open, the Haar
  probability `CompactInduction.measure K` of `K` gives `(P ∩ K) Q` the mass of `K ∩ P Q` for
  the Haar measure `RankinSelberg.normalizedCompactOpenHaar K` of `G` with `μ(K) = 1`.

Over a nonarchimedean local field `F`, for a group scheme `G` over `F` with affine, locally of
finite type structure morphism:

- `WeakExpansion.compactTestSupport_measure_eq` (**mass of the test support**). Assume `G`
  connected reductive and `i` a maximal split torus. Let `K` be a compact open subgroup of
  `G(F)` such that `K ∩ U(ψ₋)` splits along `ψ₊` (`CommonLeviSplitting.SplitsAlong K ψ₊ ψ₋`:
  every point of `K ∩ U(ψ₋)` is a product `a b` with `a ∈ K ∩ U(ψ₊⁻¹) ∩ U(ψ₋)` and
  `b ∈ K ∩ U(ψ₋) ∩ U(ψ₊)`), and let `Q ≤ K` be an open subgroup with
  `IsOuterTestSubgroup i α β Q`. Let `H` be a group with a measurable structure and
  measurable multiplication, `e : H → G(F)` a measurable homomorphism with values in
  `K ∩ P(α)`, and `μ'` a right invariant probability measure on `H`, such that every
  `p ∈ K ∩ P(α)` has `e(h)⁻¹ p ∈ U(α)` for some `h` (so that `K ∩ P(α) = e(H) (K ∩ U(α))`).
  Then

  `μ_K((P₊ ∩ K) Q) = γ⁻¹ · q · μ'(e⁻¹(K ∩ P₊ Q))`,

  as complex numbers, where `P₊ = P(ψ₊)`, `μ_K = CompactInduction.measure K`,
  `γ = RationalDynamicSource.gammaReal (α) K` and `q` is the mass of
  `sourceTestOrbit U(ψ₊) U(ψ₋) Q`, the image of `Q ∩ U(ψ₋)` in
  `(U(ψ₊) ∩ U(ψ₋)) \ U(ψ₋)`, for `DynamicCommonLeviComposition.pairQuotientMeasure K ψ₊ ψ₋`.
  That quotient measure is compatible with the Haar measures of `U(ψ₋)` and of
  `U(ψ₊) ∩ U(ψ₋)` that give the traces of `K` mass one.

- `WeakExpansion.IsOuterTestSubgroup.levi_mem_mul_iff` (`G` connected reductive, `i` a maximal
  split torus, `F` any topological field): for an outer test subgroup `Q` and a point
  `m ∈ M(α)`, `m ∈ P(ψ₊) Q` exactly when `m ∈ (P(ψ₊) ∩ M(α))(Q ∩ M(α))`. This is the previous
  lemma for `P(α) = M(α) ⋉ U(α)` and `P = P(ψ₊)`. Its hypotheses are
  `auxiliaryParabolic_le_outer`, `outerRadical_le_auxiliaryParabolic` and
  `IsOuterTestSubgroup.projection_mem`. Applied to a homomorphism `e` with values in
  `K ∩ M(α)`, it identifies the set `e⁻¹(K ∩ P(ψ₊) Q)` in the main formula with the preimage of
  `(P(ψ₊) ∩ M(α))(Q ∩ M(α))`.

## Proof of `compactTestSupport_measure_eq`

`measure_compactTestSupport` rewrites the left side as the mass of `K ∩ P₊ Q` for the
ambient Haar measure with `μ(K) = 1` (`RationalDynamicSource.ambientHaar`). Write
`N = U(-α)`, the radical of the opposite cocharacter of `α`
(`groupHom_neg_comp_eq_oppositeCocharacter`), and `ν_N` for its Haar measure with
`ν_N(K ∩ N) = 1` (`RationalDynamicSource.radicalHaar`).

1. `measureReal_compactCellSet_eq` (module `CompactTestSupportMass`), applied with
   `P = P(α)`, `O = N`, `P₊`, `U = U(α)`, the constant `c = γ⁻¹` and the cell formula
   `compactOppositeCellIntegral` for `α`, gives
   `μ(K ∩ P₊ Q) = γ⁻¹ · ν_N(Q ∩ N) · μ'(e⁻¹(K ∩ P₊ Q))`. Its hypotheses come from the module
   `RationalWeakExpansionAuxiliaryOuterCell`: `P₊ ⊆ P(α)` (`auxiliaryParabolic_le_outer`),
   `P(α) ∩ N = 1` (`eq_one_of_mem_outerParabolic_of_mem_negRadical`),
   `Q = (Q ∩ P(α))(Q ∩ N)` elementwise (`IsOuterTestSubgroup.exists_mul_negRadical`) and
   `U(α) ⊆ P₊` (`outerRadical_le_auxiliaryParabolic`); `e(H) ⊆ P(α)` normalizes `U(α)` by the
   decomposition `P(α) = M(α)U(α)`.
2. `measureReal_sourceTestOrbit_eq` (module `CompactTestSupportMass`), applied with
   `U = U(ψ₊)`, `U' = U(ψ₋)` and `N`, gives `q = ν_N(Q ∩ N)`. Its hypotheses:
   `N ⊆ U(ψ₋)` (`negRadical_le_auxiliaryRadical`), `U(ψ₋)` normalizes `N`
   (`auxiliaryRadical_conj_mem_negRadical`), `U(ψ₊) ∩ N = 1`
   (`eq_one_of_mem_auxiliaryRadical_of_mem_negRadical`), and the factorizations
   `K ∩ U(ψ₋) = (K ∩ U(ψ₊) ∩ U(ψ₋))(K ∩ N)` and the same for `Q`
   (`auxiliary_targetRadical_decomposition`, from the splitting of `K` and from the
   common-Levi splitting of `Q`). The Haar measures are those normalized on the traces of `K`
   (`Haar.subgroupCompactOpenHaar_mass`,
   `OrderedSubgroupFactorization.sourceIntersectionHaar_mass`), and
   `pairQuotientMeasure_isCompatible` is the compatibility of the quotient measure. The
   radical `U(ψ₋)`, its subgroup `U(ψ₊) ∩ U(ψ₋)` and the quotient carry their Borel
   σ-algebras.

Substituting the second equality into the first gives the result.
