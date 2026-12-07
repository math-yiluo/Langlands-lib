# Transport of normalized operators and comparison of ranges

The module `Langlands.Representation.NormalizedIntertwining.NormalizedTransport` collects
tools for comparing normalized intertwining operators `N(σ, π, s)` (module `Basic`) that arise
from different but equivalent descriptions of the same data, as in the comparison of segment
diagrams of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (Ann. Sci. ÉNS 22, 1989),
§I.11. The tools are elementary and derived, not taken from that source.

## Transport along equal block shapes

Block shapes, blocks, parameters and permutations are dependent data: the blocks of a shape
`B` are indexed by `Fin B.length`. When two descriptions produce shapes `B = B'` that are
equal but not syntactically identical, their blocks, parameters and permutations can only be
compared by heterogeneous equality.

- `heq_perm_of_val`, `heq_parameter_of_eq`: permutations of, and parameters on, `Fin n` and
  `Fin n'` with `n = n'` are heterogeneously equal when they agree after the cast
  `Fin.cast`. For permutations the agreement is asked of the underlying natural numbers.
- `heq_blocks_of_heq`: block families on equal shapes `B = B'` are heterogeneously equal when
  their blocks are, index by index after the cast.
- `normalized_transport`: let `B = B'`, and let the blocks `π`, `π'`, the parameters `s`,
  `s'` and the permutations `σ`, `σ'` be heterogeneously equal. Then there are equivalences
  `Φ` of the source induced representations and `Ψ` of the target induced representations
  such that `N(σ, π, s)` is holomorphic if and only if `N(σ', π', s')` is, and any values `A`,
  `A'` of the two families satisfy `A'(Φ f) = Ψ(A f)`. The proof substitutes the equalities,
  so that both equivalences are identities, and uses uniqueness of normalized values
  (`IsNormalizedValue.unique`, module `NormalizedValueUniqueness`).

## Comparison of ranges

- `nonempty_rangeEquiv_of_commuting`: let `A : ρ → σ` and `A' : ρ' → σ'` be intertwining
  maps, and `src : ρ ≃ ρ'`, `dst : σ ≃ σ'` equivalences with `A' ∘ src = dst ∘ A`. Then
  `dst` restricts to an equivalence of the range of `A` with the range of `A'`.
- `subrepresentationInclusion` is the inclusion `W₁ → W₂` of subrepresentations with
  `W₁ ≤ W₂`, and `subrepresentationSubtype` is the inclusion of `W` into the ambient
  representation.
- `Subrepresentation.eq_of_le_of_equiv_of_isAdmissible`: let `ρ` be admissible (smooth, with
  finite-dimensional spaces of vectors fixed by every open subgroup), and let
  `W₁ ≤ W₂` be subrepresentations with `W₁` equivalent to `W₂`. Then `W₁ = W₂`. For
  `x ∈ W₂`, smoothness gives an open subgroup `K` fixing `x`. The `K`-fixed vectors of
  `W₂` embed in those of `ρ`, so admissibility makes their space finite-dimensional. The
  inclusion `W₁ → W₂` maps the `K`-fixed vectors of `W₁` injectively into those of `W₂`, and the
  equivalence gives them the same dimension (`fixedVectorsEquiv`). So the map is
  surjective, and `x` lies in `W₁`.

- `exists_injective_rangeMap_of_commuting`: let `A : ρ → σ` and `A' : ρ' → σ'` be
  intertwining maps and `dst : σ → σ'` an injective intertwining map such that every
  `dst (A x)` is a value `A' y`. Then `dst` restricts to an injective intertwining map from
  the range of `A` to the range of `A'`.
- `Subrepresentation.eq_of_le_of_injective_of_isAdmissible` proves `W₁ = W₂` for
  subrepresentations `W₁ ≤ W₂` of an admissible representation when there is an injective
  intertwining map `W₂ → W₁`. For `x ∈ W₂`, use the same choice of an open subgroup `K`
  fixing `x` and the same finite-dimensionality argument. The inclusion and the given map
  give injections between the two spaces of `K`-fixed vectors in both directions. Their
  dimensions are equal, so the inclusion on `K`-fixed vectors is surjective.

These last statements are how ranges of normalized operators are identified: an inclusion
of ranges, together with an equivalence or an injective intertwining map in the other
direction, gives equality when the ambient representation is admissible.

## Admissibility of induced representations

- `induced_isAdmissible`: if every block `π i` is admissible, then the normalized induced
  representation `I(π, s)` (module `Basic`) is admissible for every parameter `s`. Each twist
  of an admissible block by the character `|det|^{s i}` is admissible
  (`isAdmissible_twist_iff`), the external tensor product of admissible representations is
  admissible (`FiniteTensor.isAdmissible_external`), and normalized parabolic induction
  preserves admissibility (`Parabolic.normalizedInductionAdmissibility`).
