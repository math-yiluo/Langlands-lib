# Weight-two parts under conjugation and field extension

Module `Langlands.Endoscopy.Weighted.WeightTwoDescent`, namespace
`Langlands.Endoscopy.Weighted.GradedNilpotent`.

For a cocharacter `φ` of an affine group `G` over a field `F` and `X ∈ Lie(G)(F)`,
`NoNegativeCentralizer φ X` is the condition that the only vector `c` of negative `φ`-weight
with `⁅c, X⁆ = 0` is `c = 0`. This is the second property in `IsAssociatedCocharacterData` and in
`FixedNegativeCentralizerCocharacterStatement`. The file proves the following.

- The weight of a vector and the condition `NoNegativeCentralizer` are transported by
  conjugation by a rational point.
- Under the first-order adjoint expansion (`AdjointUnipotentExpansionStatement`), conjugation by a
  rational point of the dynamic unipotent subgroup changes a weight vector only in higher
  weights.
- A weight-two vector with no negative centralizer, found after a field extension, descends to
  the weight-two leading term over the base field.

## Conjugation

- `smul_eq_targetMapLinear_innerIso`. For a rational point `g`, the adjoint action `g • Y` is the
  differential of the inner automorphism `Int(g)` (`Lie.targetMapLinear_innerIso` and
  `Geometry.Building.constantPoint_eq_sectionsCoeffEquiv`).
- `smul_mem_weightSpace_innerIso`. If `Y` has `φ`-weight `χ`, then `g • Y` has weight `χ` for
  `φ ≫ Int(g)`, by functoriality of weight spaces (`lieKernelHomLinear_mem_weightSpace`).
- `noNegativeCentralizer_innerIso`. `NoNegativeCentralizer φ X` implies
  `NoNegativeCentralizer (φ ≫ Int(g)) (g • X)`. Let `c` have negative weight for
  `φ ≫ Int(g)` with `⁅c, g • X⁆ = 0`. Then `g⁻¹ • c` has the same weight for `φ`, because
  `φ ≫ Int(g) ≫ Int(g⁻¹) = φ`. Moreover `⁅g⁻¹ • c, X⁆ = g⁻¹ • ⁅c, g • X⁆ = 0`, since
  `RationalLie.conjugation` is a Lie algebra automorphism. Hence `g⁻¹ • c = 0`, and so `c = 0`.
- `sub_smul_mem_weightAtLeast_of_mem_unipotent`. Let `G` be smooth, `u ∈ U(φ)(F)` and `X` of
  `φ`-weight `w`. Assume `AdjointUnipotentExpansionStatement`. Then
  `X - u • X ∈ 𝔤(≥ w + 1; φ ≫ Int(u))`. The point `u⁻¹` lies in `U(φ ≫ Int(u))`
  (`Dynamic.mem_unipotent_comp_innerIso_hom_iff`). The first part of the statement, for
  `H = G`, `ι = 𝟙` and the cocharacter `φ ≫ Int(u)`, applies to the vector `u • X` of weight `w`.
  Since `u⁻¹ • (u • X) = X`, this gives `X - u • X ∈ 𝔤(≥ w + 1)`.

## Field extension

Let `L` be a field extension of `k` and `ν` a cocharacter of `G` over `k`. Write `ν_L` for
`Dynamic.baseChangeCocharacter (algebraBaseMap k L) ν` and `X_L` for the extension of scalars
`(Lie.kernelFieldExtension G).toAdditive X`.

- `kernelFieldExtension_mem_iSup_weightSpace`. Extension of scalars maps the sum of the weight
  spaces `𝔤(n; ν)` over `n` satisfying a predicate `P` into the corresponding sum for `ν_L`. The
  proof is by induction on the sum, from
  `InvariantWeightPairingProof.kernelFieldExtension_mem_weightSpace`.
- `weightTwo_descent`. Suppose `X_L - Y ∈ 𝔤(≥ 3; ν_L)` for some `Y` of `ν_L`-weight `2` with
  `NoNegativeCentralizer ν_L Y`. Then `X ∈ 𝔤(≥ 2; ν)`, and every `X₂ ∈ 𝔤(2; ν)` with
  `X - X₂ ∈ 𝔤(≥ 3; ν)` satisfies `NoNegativeCentralizer ν X₂`. The weight spaces of `ν_L` are
  independent (`isInternal_weightSpace_of_isSplitTorus`).
  - Write `X = B + A` with `B ∈ 𝔤(≥ 2)` and `A` in the sum of the weights below `2`
    (`Lie.iSup_weightSpace_powerHom_eq_top`). Then `A_L` lies in `𝔤(≥ 2; ν_L)` and in the sum of
    the weights below `2`, so `A_L = 0`. Extension of scalars is injective
    (`Lie.kernelFieldExtension_injective`), so `A = 0`.
  - For `X₂` as above, `(X₂)_L - Y` lies in both `𝔤(2; ν_L)` and `𝔤(≥ 3; ν_L)`, so
    `(X₂)_L = Y`.
  - If `c` has negative `ν`-weight and `⁅c, X₂⁆ = 0`, then `c_L` has the same weight and
    `⁅c_L, Y⁆ = ⁅c, X₂⁆_L = 0` (`ContractedAdNilpotence.kernelFieldExtension_lie`). Hence
    `c_L = 0` and `c = 0`.

The theorem `weightTwo_descent` raises `maxHeartbeats` to `1600000`.
