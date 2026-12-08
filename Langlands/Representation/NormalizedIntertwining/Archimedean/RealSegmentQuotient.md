# The segment quotients `J(δ, a, a + k)` of `GL_N(ℝ)`

`realSegmentQuotientExistence` proves `SegmentQuotientExistenceFor ℝ realParameterSystem`
(module `GenericSegmentInputs`). Let `δ` be an irreducible admissible discrete series block of
`GL_d(ℝ)` with `d > 0`, and let `k ∈ ℕ` and `a ∈ ℝ`. Then some block `J` of `GL_{(k+1)d}(ℝ)`
satisfies `IsSegmentQuotient J δ k hd rfl a`: its `(𝔤, K)`-module is irreducible and admissible
and is the image of a surjective intertwiner from `δ[a + k] × δ[a + k − 1] × ⋯ × δ[a]`.

Mathematically `J` is the representation `J(δ, a, a + k)` of Mœglin–Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §I.2 and §I.5: the Langlands quotient of this
standard module. The proof realizes that Langlands quotient as a block of matrix coefficients.
Declarations are in `Langlands.NormalizedIntertwining.Archimedean`.

## Quotients by a largest proper submodule

- `quotientRep ρ R hRK` and `quotientLie π R hRL` are the actions of `K` and `L` on `V ⧸ R` for a
  subspace `R` stable under both. `quotientRep_mk` and `quotientLie_mk` compute them on classes.
- `isIrreducibleGKModule_quotient`: if `R ≠ V` is stable and contains every proper stable
  subspace, then `V ⧸ R` is irreducible. A stable subspace `W` of the quotient has a stable
  preimage. Either that preimage is everything, so `W` is everything, or it is proper, hence
  contained in `R`, so `W = 0`.

## Blocks from irreducible admissible modules

`exists_realBlock_of_irreducible`: let `n > 0` and let `(ρ, π)` be an irreducible admissible
`(𝔤𝔩_n(ℝ), O(n))`-module (`IsRealGKModule`). Then some block `J` of `GL_n(ℝ)` has an
irreducible and admissible `(𝔤, K)`-module and a bijective intertwiner from `(ρ, π)` onto it.
`realHilbertGlobalization` gives a smooth Hilbert globalization. The module `CoefficientBlock`
turns it into a block (`exists_block_of_isSmoothHilbertGlobalization`), and irreducibility and
admissibility pass along the bijection (`isIrreducibleGKModule_of_bijective`,
`isAdmissibleGKModule_of_bijective`).

## The proof of `realSegmentQuotientExistence`

Let `x₀ : RealBlock` be the parameter of `δ`: `IsRealLanglandsParameter δ [x₀]` holds and `x₀`
is a unitary discrete block (`IsRealUnitaryDiscreteBlock`), whose first component gives
`realBlockExponent x₀ = 0`. Put `s_c = a + k − c` for `c = 0, …, k` and take the
constant family `x_c = x₀`.

1. `LeviTensor.exists_realInducedEquiv` (module `LeviRealStandard`) gives a linear equivalence
   `e` that intertwines the `K`-finite real standard module of
   `ds = LeviTensor.realTwistedList x s` with the `K`-finite block induction
   `inducedKFinite (fun _ => δ) s`, the `(𝔤, K)`-module of `δ[a + k] × ⋯ × δ[a]`.
2. `LeviTensor.realRank_twistedList` and
   `Langlands.Archimedean.RealCartanBlockLayout.realRank_singleton` give
   `realRank ds = (k + 1) d`. The real parts of `s` decrease and `x₀` is discrete, so
   `LeviTensor.isRealLanglandsOrdered_twistedList` puts `ds` in Langlands order.
3. `realLeviLanglandsQuotient` is applied with its three inputs `realLeviChartIntegrable`,
   `realLeviParabolicIntegration` and `realTemperedStandardIrreducible`. It gives a proper
   stable subspace `R` of the standard module that contains every proper stable subspace.
4. The quotient by `R` is irreducible (`isIrreducibleGKModule_quotient`). It is admissible by
   `IsAdmissibleGKModule.of_surjective` applied to `realStandardAdmissible` and the quotient map.
   It is a real `(𝔤, K)`-module by `IsRealGKModule.of_surjective` applied to
   `isRealGKModule_realStandardModule`.
5. `exists_realBlock_of_irreducible` gives the block `J` and a bijective intertwiner `T` from
   the quotient onto `J.KFinite`.
6. The required map is `T ∘ R.mkQ ∘ e⁻¹`. It is surjective, and it intertwines because each
   factor does (`LeviTensor.symm_mem_coefficientIntertwiners` for `e⁻¹`, `quotientRep_mk` and
   `quotientLie_mk` for the quotient map).
