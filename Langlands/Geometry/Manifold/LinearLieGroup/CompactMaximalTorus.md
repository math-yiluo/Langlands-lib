# Maximal tori of compact linear groups

The module `Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus` proves three facts of
the structure theory of compact Lie groups for closed subgroups of the unit group of a
finite-dimensional real Banach algebra `𝔸`: conjugacy of the Lie algebra into a maximal commutative
subspace, surjectivity of the exponential map of a compact connected group, and the description of
the elements commuting with a maximal commutative subspace. The Lie algebra of a closed subgroup
`H ≤ 𝔸ˣ` is the Library's `lieSubmodule H`, the `X ∈ 𝔸` with `exp (t X) ∈ H` for every real `t`.

## Setting

* `IsInvariantPositiveForm K B`, for a subgroup `K ≤ 𝔸ˣ` and a real bilinear form `B` on `𝔸`:
  `B` is symmetric and positive definite, `B (u X u⁻¹) (u Y u⁻¹) = B X Y` for `u ∈ K`, and for
  `Z` in the Lie algebra of `K` the commutator `X ↦ Z X − X Z` is skew-adjoint for `B`. For a
  real reductive group, the symmetrized trace form of the Cartan involution and the maximal compact
  subgroup are an example (`isInvariantPositiveForm_compactToUnits_range` in
  `Langlands.Representation.RealReductive.EllipticCartanSubgroupExpProof`).
* `IsMaximalCommutative 𝔥 𝔱`, for subspaces `𝔱 ⊆ 𝔥` of `𝔸`: the elements of `𝔱` commute in `𝔸`,
  and an element of `𝔥` commuting with every element of `𝔱` lies in `𝔱`. Every subspace contains
  one (`exists_isMaximalCommutative`: a maximal element, for inclusion, of the commutative
  subspaces of `𝔥`, which exists since `𝔸` is finite-dimensional; an element of `𝔥` commuting with
  it and outside it would span a larger commutative subspace).
* `commutatorMap P` is the linear map `X ↦ P X − X P`; `expSubgroup 𝔱` is the subgroup
  `exp 𝔱` of `𝔸ˣ` for a commutative subspace `𝔱`; `identityComponent Z` is the identity
  component of a subgroup `Z ≤ 𝔸ˣ`, as a subgroup of `𝔸ˣ`.

Throughout, `H ≤ K` is a compact subgroup, `𝔥` its Lie algebra and `𝔱` a maximal commutative
subspace of `𝔥`.

## Regular elements

`exists_commutatorMap_add_smul_ker_le`: if `P`, `Q` commute and their commutator maps are
skew-adjoint for a positive definite form, some `P + c Q` has its commutant inside that of `Q`.
Otherwise for every `c` there is `X_c` with `[P + c Q, X_c] = 0` and `[Q, X_c] ≠ 0`. For `c ≠ c'`
skew-adjointness gives `(c' − c) B ([Q, X_c], Y) = 0` for every `Y` in the commutant of
`P + c' Q`, which contains `[Q, X_{c'}]`; so the vectors `[Q, X_c]`, `c = 0, 1, …, dim 𝔸`, are
pairwise orthogonal and nonzero, hence linearly independent, too many for `𝔸`.

`exists_regular_of_commute`: a commutative subspace `𝔱` with skew-adjoint commutator maps
contains `H₀` whose commutant is the common commutant of `𝔱`. Choose `H₀ ∈ 𝔱` whose commutant has
least dimension; for `T ∈ 𝔱` the previous lemma gives `c` with commutant of `H₀ + c T` inside
that of `T` and of `H₀`, and by minimality equal to that of `H₀`.

## Conjugacy

`exists_conj_mem_of_isCompact` follows Hunt's argument (G. A. Hunt, *A theorem of Élie Cartan*,
Proc. Amer. Math. Soc. 7 (1956)). Take a regular `H₀ ∈ 𝔱` and a maximum `u₀` over the compact `H`
of `u ↦ B (u X u⁻¹, H₀)`, and put `X' = u₀ X u₀⁻¹ ∈ 𝔥` (`conj_mem_lieSubmodule`). For `Z ∈ 𝔥`
the function `t ↦ B (exp (t Z) X' exp (−t Z), H₀)` has a local maximum at `0`, and its derivative
there is `B (Z X' − X' Z, H₀)` (`hasDerivAt_exp_conj`), which therefore vanishes. For
`Z = X' H₀ − H₀ X'`, which lies in `𝔥` because the Lie algebra is closed under commutators
(`Langlands.RealReductive.mul_sub_mul_mem_lieSubmodule`), skew-adjointness turns this into
`B (Z, Z) = 0`. So `X'` commutes with `H₀`, hence with `𝔱`, and lies in `𝔱` by maximality.

## The torus `exp 𝔱`

`isClosed_expSubgroup`: `T = exp 𝔱` is closed when `𝔱` is maximal commutative in the Lie algebra
of a closed `H`. The closure `T̄` is a commutative closed subgroup of `H`. An element `Y` of its
Lie algebra satisfies `exp (s Y) exp (t X) = exp (t X) exp (s Y)` for `X ∈ 𝔱`; differentiating
twice (`commute_of_forall_commute_exp`) shows that `Y` commutes with `X`, so `Y ∈ 𝔱`. The
exponential chart of `T̄` (`isExpLieAlgebra_of_isClosed`) then shows that `T` contains a
neighbourhood of `1` in `T̄`, and a subgroup that is a neighbourhood of `1` in its closure is closed.

## Surjectivity of the exponential map

`subset_expUnit_image_of_isCompact`: if `H` is compact and connected, `H ⊆ exp 𝔥`. Let
`E = exp 𝔥`; it is stable under conjugation by `H` (`conj_mem_expUnit_image`).

* `E` is closed (`isClosed_expUnit_image`): by conjugacy, `E` is the image of the compact set
  `H × exp 𝔱` under `(u, t) ↦ u t u⁻¹`.
* `E` is open in `H`, by strong induction on `dim 𝔥`. Let `g = exp X`, `X ∈ 𝔥`.
  * If `g` is central in `H` (`exists_open_subset_expUnit_image_of_central`): conjugate `X` into
    `𝔱`, so `g = exp X'` with `X' ∈ 𝔱`. Near `g`, `y = g exp Z` with `Z ∈ 𝔥`
    (`exists_nhds_one_subset_expUnit_image`); conjugating `Z` into `𝔱` by `w ∈ H`, which commutes
    with `g`, gives `y = w⁻¹ exp (X' + w Z w⁻¹) w ∈ E`.
  * Otherwise let `Z⁰` be the identity component of the centralizer of `g` in `H`, a compact
    connected subgroup. Its Lie algebra is a proper subspace of `𝔥`: if it were `𝔥`, every
    `exp W`, `W ∈ 𝔥`, would commute with `g`, and since these generate the connected group `H`
    (`IsExpLieAlgebra.closure_range_expG`), `g` would be central
    (`commute_of_forall_commute_expUnit`). By induction `Z⁰ ⊆ exp (Lie Z⁰) ⊆ E`. Then
    `exists_open_subset_expUnit_image_of_identityComponent` applies the Library's semisimple
    conjugation coordinates `(v₁, v₂) ↦ exp v₁ (g exp v₂) exp (−v₁)`
    (`IsExpLieAlgebra.semisimpleConjugationCoordinates`), with `v₁` in the range and `v₂` in the
    kernel of `Ad (g⁻¹) − 1` on `𝔥`. These subspaces are complementary by
    `Langlands.LinearAlgebra.fixedSpaceBilinearSplitting`, `B` restricted to `𝔥` being invariant
    under `Ad (g⁻¹)` and positive definite. The coordinates cover a neighbourhood of `g` in `H`,
    `exp v₂` commutes with `g` and lies in `Z⁰` (`expUnit_smul_mem_identityComponent`), and
    `g ∈ Z⁰`, so `g exp v₂ ∈ Z⁰ ⊆ E` and its conjugate by `exp v₁ ∈ H` lies in `E`.
* `E` contains `1`, and `H` is connected, so `E ⊇ H`.

## Elements commuting with a maximal commutative subspace

`exists_mem_expUnit_eq_of_commute`: if `H` is compact and connected and `t ∈ H` commutes with
every element of `𝔱`, then `t = exp Y` with `Y ∈ 𝔱`. Let `H'` be the identity component of the
centralizer of `t` in `H`. Writing `t = exp Z₀` with `Z₀ ∈ 𝔥`, the one-parameter subgroup
`exp (s Z₀)` commutes with `t`, so `t ∈ H'`; the one-parameter subgroups of `𝔱` commute with `t`
too, so `𝔱` lies in, and is maximal commutative in, the Lie algebra of `H'`. Surjectivity for the
compact connected `H'` gives `t = exp Z₁` with `Z₁` in its Lie algebra, conjugacy gives `u ∈ H'`
with `u Z₁ u⁻¹ ∈ 𝔱`, and `u` commutes with `t`, so `t = u t u⁻¹ = exp (u Z₁ u⁻¹)`.
