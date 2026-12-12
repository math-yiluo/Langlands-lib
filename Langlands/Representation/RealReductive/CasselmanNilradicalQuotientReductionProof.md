# Proof of the reduction of the nilradical quotient theorem

`casselmanNilradicalQuotientReduction` proves
`CasselmanNilradicalQuotientReductionStatement`: Osborne's finite generation
(`OsborneFiniteGenerationStatement`), the algebraic subquotient theorem
(`AlgebraicSubquotientTheoremStatement`), Hilbert globalization of subquotients
(`SubquotientGlobalizationStatement`), vanishing of chamber expansions
(`ChamberExpansionVanishingStatement`) and the asymptotic expansion of matrix
coefficients (`CoefficientAsymptoticsStatement`) imply
`CasselmanNilradicalQuotientStatement`. That statement says: in inner type, for a
minimal parabolic pair `P` and a nonzero finitely generated admissible
`(𝔤_ℂ, K)`-module `X`, the quotient `X ⧸ 𝔫_ℂ X` is finite-dimensional and
`𝔫_ℂ X ≠ X`.

## Route

1. *Finite dimension.* Osborne's statement makes `X` finitely generated over
   `U(𝔫_ℂ)`, so `X ⧸ 𝔫_ℂ X` is finite-dimensional
   (`GKModule.finiteDimensional_quotient_nilradicalPower_one`, module
   `GKModuleMaximalQuotient`).
2. *An irreducible quotient.* Suppose `𝔫_ℂ X = X`. Since `X` is nonzero and
   finitely generated, it has an irreducible quotient `Q`
   (`GKModule.exists_irreducible_quotient`), and `𝔫_ℂ Q = Q`
   (`GKModule.nilradicalPower_one_eq_top_of_surjective`).
3. *A Hilbert globalization.* By the algebraic subquotient theorem, `Q` is a
   quotient of a submodule `W` of the Harish-Chandra module of a minimal principal
   series `π = Ind_P(σ ⊗ ν)`. This `π` is admissible
   (`normalizedInductionAdmissible`) and `K` acts on it unitarily
   (`normalizedInductionCompactUnitary`), so the globalization statement gives a
   Hilbert representation `π'`, admissible and unitary on `K`, whose
   Harish-Chandra module is equivalent to `Q`. Irreducibility
   (`NilradicalQuotientReduction.isIrreducible_of_isEquivalent`) and the
   equality `𝔫_ℂ = everything` (through the surjective equivalence) pass to the
   Harish-Chandra module of `π'`.
4. *The opposite pair.* `NilradicalQuotientReduction.oppositeRegular P` is the
   parabolic pair with the same split part and regular element `-H₀`. It is
   minimal when `P` is (`isMinimal_oppositeRegular`; minimality only involves the
   split part), and the negative `-α` of a positive root `α` of `P` is a positive
   root of it (`neg_mem_positiveRoots_oppositeRegular`).
5. *Negative root vectors span.*
   `NilradicalQuotientReduction.mem_span_of_nilradicalPower_eq_top`: if
   `𝔫_ℂ V = V` for the Harish-Chandra module `V` of `π'`, every vector of `V` is a
   sum of vectors `dπ'(Y) z` with `Y` in the root space `𝔤_{-β}` of the opposite
   pair, `β` a positive root of the opposite pair. Indeed `𝔫_ℂ` is the base change
   of `𝔫 = ⊕_{α > 0} 𝔤_α`, so `dπ'` of an element of `𝔫_ℂ` is a complex
   combination of `dπ'(Y)` with `Y ∈ 𝔤_α`, `α` positive for `P`, and
   `𝔤_α = 𝔤_{-(-α)}` with `-α` positive for the opposite pair.
6. *Contradiction.* `NilradicalVanishing.false_of_mem_span_negativeRootVectors`
   (module `HilbertNilradicalVanishing`), applied to `π'` and the opposite pair,
   with the asymptotics and vanishing statements, shows that this is impossible.

## Modules

* `GKModuleMaximalQuotient`: irreducible quotients of finitely generated modules,
  and nilradical quotients.
* `HilbertCoefficientShift`: the shift identity for matrix coefficients along
  root vectors and its iteration.
* `HilbertSplitGrowth`: the uniform exponential bound for matrix coefficients on
  the closed positive chamber.
* `HilbertNilradicalVanishing`: the analytic contradiction.

## Source

Nolan R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, Theorem 3.8.3,
printed pp. 98–100, proves `𝔫 X ≠ X` for finitely generated admissible modules;
Corollary 3.7.2 gives finite generation over `U(𝔫_ℂ)`. The proof here follows the
asymptotic route of W. Casselman and D. Miličić, *Asymptotic behavior of matrix
coefficients of admissible representations*, Duke Math. J. 49 (1982), 869–930, 8.16–8.21,
printed pp. 912–914, with the changes described in the module
`HilbertNilradicalVanishing`.
