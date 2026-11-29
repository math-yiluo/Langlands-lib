# Fixed vectors of a Heisenberg-type representation under an Iwahori factorization

This module studies an irreducible representation `η` of a subgroup `J₁` of a group `G` that acts
on a normal subgroup `H₁ ≤ J₁` by the scalars of a character `θ`, with `(dim η)² = [J₁ : H₁]`.
This is the shape of the Heisenberg representation of Bushnell–Kutzko (1993), Proposition (5.1.1),
printed p. 158, attached to a simple character `θ ∈ C(𝔄, 0, β)` on `H¹(β, 𝔄) ≤ J¹(β, 𝔄)`.
The results are stated for an arbitrary group and subgroups. They are used for subgroups `L`,
`M`, `U` of `G` (lower unipotent, Levi and upper unipotent parts relative to a decomposition of
the underlying vector space) and for the vectors `η^{J₁ ∩ U}` fixed by `J₁ ∩ U`. The arguments are
standard finite group theory. The results are derived here and are not statements of the book.
The representation spaces `W` are finite-dimensional complex vector spaces
(`FiniteDimensional ℂ W`), except in the results that do not need it, such as
`span_translates_eq_top`.

## Definitions

- `fixedSubspace η K`: for a representation `η` of `J₁` and any subgroup `K` of `G`, the vectors
  fixed by every `η(j)` with `j ∈ J₁ ∩ K`.
- `quotientAverage ρ D htriv`: for a representation `ρ` of `Γ` that is trivial on a normal subgroup
  `D` of finite index, the operator `[Γ : D]⁻¹ ∑_{γ ∈ Γ/D} ρ(γ)`. It is Mathlib's
  `Representation.averageMap` of the representation `ρ.ofQuotient D` of `Γ/D`.
- `IsIwahoriFactorization J₁ L M U`: every element of `J₁` is a product `l m u` with
  `l ∈ J₁ ∩ L`, `m ∈ J₁ ∩ M`, `u ∈ J₁ ∩ U`, and `M` normalizes both `U` and `L`, in the form
  `m⁻¹ u m ∈ U` and `m⁻¹ l m ∈ L`.
- `IsHeisenbergPair H₁ J₁ η θ`: `H₁ ≤ J₁`, `H₁` is normal in `J₁`, `η` is irreducible, `η(h)` is the
  scalar `θ(h)` for `h ∈ H₁`, and `(dim η)² = [J₁ : H₁]` (`Subgroup.relIndex`).
- `IsHeisenbergPair.fixedProjection hη K hθK`: when `θ` is trivial on `H₁ ∩ K`, the average of `η`
  over `(J₁ ∩ K)/(H₁ ∩ K)`, built from `quotientAverage`.

## Results and proofs

- `fixedSubspace_stable`: if `m⁻¹ k m ∈ K` for all `m ∈ M`, `k ∈ K`, then `η(m)` preserves
  `fixedSubspace η K` for `m ∈ J₁ ∩ M`. Proof: `η(j) η(m) w = η(m) η(m⁻¹ j m) w`.
- `finrank_invariants_mul_index_of_trace_support`: if `ρ` is trivial on a normal subgroup `D` of
  finite index and its character vanishes off `D`, then `dim ρ^Γ · [Γ : D] = dim W`. Proof: `ρ`
  factors through `Γ/D`, and Mathlib's `Representation.card_inv_mul_sum_char_eq_finrank` computes
  `dim ρ^Γ` as the average of the character over `Γ/D`. Only the identity coset contributes.
- `quotientAverage_mem`, `quotientAverage_eq_self`, `comp_quotientAverage`, `quotientAverage_comp`:
  the average maps into the invariants, is the identity on them, satisfies `A ∘ π = A` for every
  linear map `A` with `A ∘ ρ(γ) = A` for all `γ`, and satisfies `π ∘ ρ(γ) = π`. These follow from
  Mathlib's `Representation.averageMap_invariant`, `Representation.averageMap_id` and
  `GroupAlgebra.mul_average_right`.
- `finrank_fixedSubspace_mul_relIndex` (and `IsHeisenbergPair.finrank_fixedSubspace_mul`): if `θ`
  is trivial on `H₁ ∩ K`, then `dim η^{J₁ ∩ K} · [J₁ ∩ K : H₁ ∩ K] = dim η`. Proof: the Library's
  `character_eq_zero_of_scalar_index` shows that the character of `η` vanishes off `H₁`. Restricted
  to `J₁ ∩ K`, the representation is trivial on `H₁ ∩ K`, so the previous result applies.
- `IsHeisenbergPair.finrank_pos`, `relIndex_ne_zero`, `fixedSubspace_ne_bot`: consequences of this
  formula and of `dim η > 0`. `IsHeisenbergPair.apply_eq_self`: elements of `H₁ ∩ K` act trivially
  when `θ` is trivial on `H₁ ∩ K`.
- `span_translates_eq_top_of_stable`: suppose `J₁ = (J₁ ∩ A)(J₁ ∩ M)(J₁ ∩ B)`, and a nonzero subspace
  `Z` is stable under `J₁ ∩ M` and `J₁ ∩ B`. Then the translates `η(a) Z`, `a ∈ J₁ ∩ A`, span `W`.
  Proof: for `j ∈ J₁`, factor `j a = a' m b`, so the span is `J₁`-stable. It contains `Z`, so it is
  all of `W` by irreducibility. `span_translates_eq_top` is the case where `Z` consists of vectors
  fixed by `J₁ ∩ B`.
- `finrank_le_relIndex_mul_of_span`: suppose the relative index `[J₁ ∩ A : H₁ ∩ A]` is finite
  (hypothesis `hfin`: the natural-number index `H₁.relIndex (J₁ ⊓ A)` is nonzero; Mathlib's index
  is `0` for an infinite coset space). If the translates `η(a) Z` with `a ∈ J₁ ∩ A` span `W` and
  `H₁ ∩ A` fixes `Z` pointwise, then `dim W ≤ [J₁ ∩ A : H₁ ∩ A] · dim Z`. Proof: the coset space
  `Q = (J₁ ∩ A)/(H₁ ∩ A)` is finite by `hfin`, and `W` is the image of the map `(Q → Z) → W` that
  sends `f` to `∑_{q ∈ Q} η(q̃) f(q)`, where `q̃` is a representative of `q`.
- `IsIwahoriFactorization.symm`: inverting the factors gives `J₁ = (J₁ ∩ U)(J₁ ∩ M)(J₁ ∩ L)`.
- `IsHeisenbergPair.relIndex_lower_eq_upper`: for an Iwahori factorization with `θ` trivial on
  `H₁ ∩ L` and `H₁ ∩ U`, `[J₁ ∩ L : H₁ ∩ L] = [J₁ ∩ U : H₁ ∩ U]`. Proof: the translates of
  `η^{J₁ ∩ U}` under `J₁ ∩ L` span `W`, so the dimension formula and the bound give one
  inequality. The symmetric factorization gives the other.
- `IsHeisenbergPair.eq_fixedSubspace_of_stable`: under the same hypotheses, every nonzero
  `J₁ ∩ M`-stable subspace `Z` of `η^{J₁ ∩ U}` equals `η^{J₁ ∩ U}`. So `J₁ ∩ M` acts irreducibly on
  `η^{J₁ ∩ U}`. Proof: the translates of `Z` under `J₁ ∩ L` span `W`. The bound and the equality
  of indices then give `dim Z ≥ dim η^{J₁ ∩ U}`.
- `IsHeisenbergPair.fixedProjection_mem`, `fixedProjection_eq_self`, `comp_fixedProjection`,
  `fixedProjection_comp`, `fixedProjection_ne_zero`: `fixedProjection hη K hθK` is a projection
  onto `η^{J₁ ∩ K}`. It absorbs `η(k)` for `k ∈ J₁ ∩ K` on the right, satisfies `A ∘ π = A` for
  every `A` with `A ∘ η(k) = A` for all `k ∈ J₁ ∩ K`, and is nonzero.
