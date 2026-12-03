# The constants of the regular-point weak expansion from test vectors

This module proves that, at the regular unitary twists satisfying a predicate `Q`, the weak
Jacquet decompositions and the test vectors determine the constants of the regular-point weak
expansion:

`weakExpansionRegularConstantsOn_of_steps`: for every `Q`,
`WeakJacquetRegularDecompositionOnStatement … Q` and `WeakExpansionRegularTestVectorOnStatement … Q`
imply `WeakExpansionRegularConstantsOnStatement … Q`.

The three statements come from the proof of Proposition V.1.1 in J.-L. Waldspurger, *La
formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*, J. Inst. Math.
Jussieu 2 (2003), printed pp. 289–292. The decomposition is assertion (1), the test vectors
are the computation of formulas (3) and (4), and the constants statement is the conclusion
`γ(P, s, ω) = γ(G|M')^{-1}`. The first and third are defined in
`RationalWeakExpansionRegularOnPredicate` and the second in
`RationalWeakExpansionRegularTestVectors`. In the source, the constants are separated by
assertion (1), which is why the decomposition is a hypothesis here.

## Abstract separation lemmas

- `eq_one_of_coefficient_testVector`. Let `J` be a finite index type and `W`, `L t` (`t ∈ J`)
  complex functions of `(v, ℓ, x)` with `W = Σ_t c_t L_t`. Suppose that
  `P t ℓ x (E v t) = κ L t v ℓ x`, where `κ ≠ 0`, `E` is a surjective map to a product of
  additive monoids `∏_t W_t`, `P t ℓ x 0 = 0` for all `t, ℓ, x`, and for each `t` there are
  `ℓ, x, w` with `P t ℓ x w ≠ 0`. Suppose finally that, if `L s` does not vanish identically, some `ℓ` satisfies
  `W(v, ℓ, x) = L s v ℓ x` for all `v, x` and `L s v ℓ x ≠ 0` for some `v, x`. Then `c_s = 1`.
  Proof: a preimage under `E` of `Pi.single s (E v₀ s)` is a vector `v` with `L t v = 0` for
  `t ≠ s` and `L s v = L s v₀`. A preimage of `Pi.single s w` with `P s ℓ x w ≠ 0` shows that
  `L s` does not vanish identically. For the dual vector `ℓ` of the hypothesis and a point where
  `L s v₀ ℓ x ≠ 0`, the expansion at the isolating vector `v` reads
  `L s v₀ ℓ x = c_s L s v₀ ℓ x`.
- `eq_one_of_decomposition_testVector` specializes this to a decomposition into irreducibles.
  Let `τ_t` be smooth irreducible representations of a topological group `M` in which every
  open subgroup contains a compact open subgroup. Let `E` and `Ed` be surjective maps onto
  `∏_t W_t` and `∏_t SmoothDual(τ_t)`, and `g` a map that takes the value `1`. Suppose
  `⟨Ed(ℓ)_t, τ_t(g x) E(v)_t⟩ = κ L t v ℓ x` with `κ ≠ 0`. Then the previous lemma applies with
  `P t ℓ x w = ⟨Ed(ℓ)_t, τ_t(g x) w⟩`. Clearly `P t ℓ x 0 = 0`. For each `t`, some
  `P t ℓ x w` is nonzero: `W_t` is nonzero because
  `τ_t` is irreducible (`Representation.irreducible_iff_isSimpleModule_asModule`), and the
  smooth dual separates the vectors of `W_t` (`smoothBidual_injective_of_compact_cofinal`).
  This gives `y` and `w` with `y(w) ≠ 0`. A preimage `ℓ` of `Pi.single t y` under `Ed` and a
  point `x` with `g x = 1` then give `P t ℓ x w = y(w) ≠ 0`.
- `unitaryWeightProjection_surjective`: the projection `unitaryWeightProjection` of an
  admissible representation onto its unitary part is surjective, because it fixes every vector
  of that part (`Submodule.projection_apply_left`).

## Proof of `weakExpansionRegularConstantsOn_of_steps`

Fix the data of `WeakExpansionRegularConstantsOnStatement` at a regular twist `χ` with `Q χ`,
a family `c` expanding the weak coefficients of pure tensors, and an index `s`. The
decomposition supplies admissible irreducible representations `τ_t` of `M'(F)`, equivalences
`e` and `eDual` of the unitary parts of the two normalized Jacquet modules with `∏_t τ_t` and
`∏_t τ̌_t`, and the coefficient identity

`⟨eDual(ℓ̄)_t, τ_t(m') e(v̄)_t⟩ = γ(G|M') L_t(v ⊗ ℓ)(m')`,

where `v̄` and `ℓ̄` are the unitary projections of the Jacquet images of `v` and `ℓ`, and `m'`
acts through `leviRationalPointHomeomorph`. `eq_one_of_decomposition_testVector` is applied
with `E(v) = e(v̄)`, `Ed(ℓ) = eDual(ℓ̄)`, `κ = γ(G|M')` and the expansion by `c`. Its other
hypotheses are checked as follows.

- Every open subgroup of `M'(F)` contains a compact open subgroup
  (`openSubgroupContainsCompactOpen`, `M'(F)` being locally compact as a closed subgroup).
- `γ(G|M') > 0` (`RationalDynamicSource.gammaReal_pos_of_smooth`).
- `leviRationalPointHomeomorph` takes the value `1`.
- `unitaryJacquetProjection` is the composite of the Jacquet quotient map with the projection
  onto the unitary weight part for the specified action on the coinvariants. Both maps are
  surjective by `Jacquet.mk_surjective` and `unitaryWeightProjection_surjective`. Composing
  with `e` and `eDual` gives the surjections `E` and `Ed`.
- The coefficient identity fixes the lower coefficient family in the separation lemma. The
  remaining pointwise premise at `s` is the instance of
  `WeakExpansionRegularTestVectorOnStatement` for the supplied extensions and identity terms.
