# Proof of the reduction of the Swan conductors of an induced representation at a point

Module `Langlands.Correspondence.Laumon.InducedCompletionSwanReduction`, namespace
`Langlands.Henniart.Laumon`.

```lean
theorem inducedCompletionSwanReduction : InducedCompletionSwanReductionStatement.{u, v}
```

proves the statement of `Langlands.Correspondence.Laumon.InducedCompletionSwanReductionStatement`:
`LadicSwanInductionStatement`, `InducedRestrictionSwanStatement`,
`CoverPlaceDoubleCosetStatement`, `CoverCompletionInvariantsStatement` and
`CoverCompletionSwanStatement` imply `InducedCompletionSwanStatement.{u, v}`. Its axioms are
`propext`, `Classical.choice` and `Quot.sound`. The module imports
`Langlands.Correspondence.Laumon.InducedCompletionSwanReductionStatement`,
`Langlands.Correspondence.Laumon.GaloisTransportOpenEmbedding`,
`Langlands.Correspondence.Laumon.CompletionSwanTransport`,
`Langlands.Weil.Representation.InductionTransport` and
`WeilConjectures.AlgebraicGeometry.Curve.AdelicStructureSheaf` (for the `k`-algebra structure
`functionFieldAlgebra` of a function field).

## Notation

`f : Y → X`, `τ`, `A`, `x`, `cx`, `cy` are the data of `InducedCompletionSwanStatement`.
`G = Gal(K(X)^sep/K(X))`; `D = Gal(K(X)^sep/K_Q)` is the decomposition group of the place of `cx`,
included in `G` by `ιD = AlgEquiv.restrictScalarsHom K(X)`; `H = Gal(K(Y)^sep/K(Y))`, included by
`ιH = galoisTransportHom τ hτ`. The datum of `cx` has Laurent series field `F = κ((t))` and
isomorphism `φ : Gal(F^sep/F) ≃ D`.

## Proof of `inducedCompletionSwanReduction`

1. `CoverPlaceDoubleCosetStatement` gives representatives `s y ∈ G`, for the closed points `y`
   above `x`, of the double cosets `ιD(D) \ G / ιH(H)`, such that the valuation
   `a ↦ v_x(s y (τ a))` has the valuation ring of the datum of `cy y`. The index type is the
   subtype of `fibreFinset f x` (module
   `Langlands.Correspondence.Laumon.FinitePushforwardConductorReduction`).
2. `InducedRestrictionSwanStatement` is applied with the local field `F`, `f = φ⁻¹` (a
   homeomorphism, so an embedding with full range), `ιD` (continuous by
   `Langlands.BrauerComparison.krullRestrictScalars`), `ιH` (an open embedding with range of finite index,
   `isOpenEmbedding_galoisTransportHom` and `finiteIndex_range_galoisTransportHom`) and these
   representatives. The prime `ℓ` is invertible in the residue field of `F`
   (`natCast_ne_zero_residue_datum`). The left side of the target becomes `deg x` times a sum
   over the points `y` above `x`. The right side of the target, a `finsum` over those points, is
   the same finite sum (`finsum_finitePoints_fibre_eq_sum`, `Finset.sum_coe_sort`), and the two
   are compared term by term.
3. The term of `y` is `degreeOver_mul_ladicSwan_summand_eq`. Its proof:
   * `ladicSwan_induce_restrictInduceSubgroup_eq`: the Swan conductor along `φ⁻¹` of the
     representation of `D` induced from `restrictInduceSubgroup ιD ιH s` equals the Swan
     conductor over `F` (along the identity of `Gal(F^sep/F)`) of the representation induced along
     the inclusion `Gal(F^sep/E) → Gal(F^sep/F)`, where `E = pointCoverCompletionField cx τ s`, of
     `A` restricted along `pointCoverCompletionHom cx τ s`. Proof: `ladicSwan_comp_mulEquiv`
     (module `CompletionSwanTransport`) restricts along `φ`;
     `mem_fixingSubgroup_pointCoverCompletionField_iff` shows that `γ` fixes `E` exactly when
     `φ(γ)` lies in `restrictInduceSubgroup` (for `b ∈ K(Y)`, `s⁻¹ φ(γ) s` fixes `τ(b)` iff `γ` fixes
     `ι(s(τ b))`, by `ι ∘ φ(γ) = γ ∘ ι` and injectivity of `ι`, and fixing the generators of `E`
     is fixing `E`); `restrictInduceAlongEquiv` (module `InductionTransport`) then identifies the
     restricted induced representation, with `pointCoverDecompositionHom`, and
     `restrictInduceConj_comp_pointCoverDecompositionHom` identifies the composite of
     `restrictInduceConj` with it as `pointCoverCompletionHom`.
   * The restriction of `A` along `pointCoverCompletionHom` is continuous
     (`continuous_pointCoverCompletionHom`, from the factorization through
     `restrictInduceConj`, which is continuous by `continuous_restrictInduceConj`) and has a
     finite model (`isLadicDefinedOverFiniteExtension_restrict_hom`). `F` has characteristic
     `char k` (`charP_laurentSeries_datum`, from `ringChar_datum_κ`: `k → K(X) → K_Q → κ((t)) ← κ`
     are maps of fields).
   * `degreeOver_mul_ladicSwan_induceAlong_eq` applies `LadicSwanInductionStatement` to `E / F`
     with the local-field structure `localTopologicalData F E`: the induced Swan conductor is
     `f (sw_E + (δ + 1 − e) dim A)`. `CoverCompletionSwanStatement` (with `c = cy y`) replaces
     `sw_E` by `sw_y(A)`, and `CoverCompletionInvariantsStatement` gives `e = e_y`,
     `f · deg x = deg y` and `differentIdeal = 𝔪^{δ_y}`. Since also `differentIdeal = 𝔪^δ` and the
     powers of the maximal ideal of the discrete valuation ring of `E` are distinct
     (`Ideal.pow_right_strictAnti`), `δ = δ_y`. The identity
     `deg x · f (L + (δ + 1 − e) d) = deg y (L + (δ_y + 1 − e_y) d)` is
     `inducedCompletionSwan_summand_arith`.
