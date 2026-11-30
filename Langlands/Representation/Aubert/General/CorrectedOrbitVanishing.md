# Vanishing of a corrected graded piece from vanishing coefficients

Module `Langlands.Representation.Aubert.General.CorrectedOrbitVanishing`,
namespace `Langlands.Aubert.General.CorrectedFiltration`.

This module gives a criterion for the corrected support filtration
`CorrectedFiltration.step` of `r_I(E_J)`, with `J = S \ s`, to stay unchanged
at a grade. The criterion applies when the support difference at that grade
is the single cell `P_J m⁻¹ P_I`. Each declaration below is generic in the
families `P M U`.

## Declarations

* `relations_one_eq_coinvariants_ker`: for a representation `ρ` of a group
  and a subgroup `N`, the relation submodule
  `Jacquet.Localization.relations ρ N 1` with trivial character equals
  Mathlib's `Representation.Coinvariants.ker (ρ.comp N.subtype)`.
* `conjPreimage Q₁ N₂ m`: the subgroup `{p ∈ Q₁ : m p m⁻¹ ∈ N₂}` of `Q₁`
  (`mem_conjPreimage`).
* `orbitCompactInduced_mem_relations` (orbit vanishing). Assume:
  * `Q₂ = M₂ ⋉ N₂` (`IsSemidirectDecomposition`), with continuous Levi
    projection;
  * `Q₁`, `Q₂` and `N₂` are closed;
  * `N₂ ∩ Q₂` is a limit of compact subgroups;
  * the projection preserves `Q₂ ∩ m Q₁ m⁻¹`, that is,
    `m⁻¹ q m ∈ Q₁ → m⁻¹ proj(q) m ∈ Q₁`;
  * `τ` is a smooth representation of `Q₁` all of whose vectors lie in the
    coinvariant relations for `conjPreimage Q₁ N₂ m`.

  Then every function of the orbit piece
  `c-Ind_{Q₂ ∩ m Q₁ m⁻¹}^{Q₂}(τ ∘ Ad(m⁻¹))` lies in its `N₂ ∩ Q₂`-relations.
  These are the actual `Geometric.orbitStabilizer` and
  `Geometric.stabilizerToInducing`.
* `inducingCoefficient_mem_ker` (coefficient vanishing). Assume:
  * `P_J = M_J ⋉ U_J`;
  * `U_K ≤ P_J` and `U_J ≤ U_K`;
  * `m x m⁻¹ ∈ U_I` for `x ∈ M_J ∩ U_K`;
  * every vector of `ρ` is a `U_K`-relation, that is, `ρ_{U_K} = 0`.

  Then every vector of the coinvariants `ρ_{U_J}`, with its unnormalized
  `P_J`-action `Jacquet.Localization.action`, lies in the coinvariant
  relations for `conjPreimage P_J U_I m`.
* `step_succ_eq_of_orbitPiece_mem_relations` (step criterion). Assume
  `SurvivingSupportHypotheses P T cs I s i m`, unimodularity of every `U_J`,
  closed `P_J`, compact `P_J \ G`, and a σ-compact Hausdorff ambient group.
  If every function of the actual orbit piece
  `(Geometric.orbitPiece (P J) (P I) m).obj (inducingObject P M U h E J)`
  lies in its `U_I ∩ P_I`-relations, then
  `step … E I s (i + 1) = step … E I s i`.

## Proofs as implemented

*Orbit vanishing* applies
`Induction.compactInduced_mem_kernel_coinvariants_ker` (module
`SplitKernelCoinvariantVanishing`) inside the group `Q₂`. It uses:

* the Levi projection `r = hQ.projection : Q₂ →* M₂` and its section, the
  inclusion `M₂ → Q₂` (`IsSemidirectDecomposition.projection_levi`,
  `continuous_levi_inclusion`);
* `H = orbitStabilizer Q₁ Q₂ m`, which is closed (`isClosed_orbitStabilizer`);
* `r.ker = N₂ ∩ Q₂` (`mem_projection_ker`, `isClosed_projection_ker`);
* the coefficient `τ ∘ stabilizerToInducing`, which is smooth by
  `continuous_stabilizerToInducing` and `isSmooth_comp`.

The coefficient hypothesis is transported to `H ∩ r.ker` by
`coinvariants_ker_comp_le_of_range₂`. The transport works because
`u ↦ m⁻¹ u m` maps `{u ∈ N₂ ∩ Q₂ : m⁻¹ u m ∈ Q₁}` onto `conjPreimage Q₁ N₂ m`.
The conclusion is converted to `relations … 1` by
`relations_one_eq_coinvariants_ker`.

*Coefficient vanishing*: since `ρ_{U_K} = 0`, it is enough to show that the
class of a generator `ρ(x) y - y` (with `x ∈ U_K`) is a coinvariant relation
in `ρ_{U_J}`. Write `x = l u` with `l = proj_J(x) ∈ M_J` and `u ∈ U_J`
(`IsSemidirectDecomposition.projection_inv_mul_mem`). Then `l = x u⁻¹ ∈ U_K`
because `U_J ≤ U_K`, so `m l m⁻¹ ∈ U_I`, that is, `l ∈ conjPreimage P_J U_I m`.
Since `[ρ(u) y] = [y]` in `ρ_{U_J}`, the class `[ρ(x) y - y]` equals
`l · [y] - [y]` (`Jacquet.Localization.action_mk`).

*Step criterion*: take `f` supported in `G_{θ_{i+1}'}`. The
restriction `stepRestriction` (module `CorrectedGradedReduction`) maps `f` to
the orbit piece; it is surjective (`stepRestriction_surjective`) and its
kernel is `inductionStep … i` (`stepRestriction_eq_zero_iff`). By hypothesis
`stepRestriction f` is a `U_I`-relation. Then
`Jacquet.Localization.relations_map_of_surjective` gives a `U_I`-relation `v`
of the step subrepresentation with the same image. So `f - v` is supported
in `G_{θ_i'}`, and `v` maps to zero in `r_I(E_J)`
(`relations_subrepresentation_le`). Hence the class of `f` lies in the lower
step.

## Provenance and scope

This is an internal reduction for the corrected Aubert filtration (Aubert,
erratum 1996, pp. 4688–4689, with Ban–Jantzen 2016, Section 4). It
formalizes the vanishing half of the geometric-lemma analysis of one orbit.
The proof route is new and uses only the modules named above. No
statement is attributed to an original source. No finite-length,
admissibility or irreducibility premise is used. All universes are
independent.
