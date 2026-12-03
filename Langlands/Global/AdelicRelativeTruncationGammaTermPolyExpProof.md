# The terms of Arthur's `Γ'` expansion paired on a Levi quotient are polynomial exponential

Module `Langlands.Global.AdelicRelativeTruncationGammaTermPolyExpProof`, namespace
`Langlands.Global`. It proves the proposition `RelativeTruncationGammaTermPolyExpStatement` of the
module `Langlands.Global.AdelicRelativeTruncationGammaTermPolyExpStatement` as the theorem

- `relativeTruncationGammaTermPolyExp : RelativeTruncationGammaTermPolyExpStatement`,

at exactly that type, with every hypothesis of the statement. The axioms used are `propext`,
`Classical.choice` and `Quot.sound`.
[Statement](AdelicRelativeTruncationGammaTermPolyExpStatement.md)

## The result

There is a threshold `c₀` and, for all bounds `b` (number of summands) and `n` (degrees), a degree
budget `l` with the following property. Let `R ⊆ Q` be standard parabolic subgroups (simple roots
`SR ⊆ SQ`), `μ_M` a Haar measure on `M_Q(𝔸)¹`, `φ`, `ψ` automorphic forms on
`Q(F) U_Q(𝔸) \ G(𝔸)` whose constant terms along `R` are sums `φ_R = ∑_{j < k} f_j`,
`ψ_R = ∑_{j' < k'} f'_{j'}` (`k, k' ≤ b`) of functions with polynomial orbits along `A_R` of
exponents `λ_j`, `λ'_{j'}` and degree at most `n`, `g ∈ G(𝔸)` and `T₁` with `c₀ < α(T₁)` for all
simple roots `α`. Then there is a function `P ∈ PE_{≤ l}(A)` on `𝔞_0`, whose exponent set `A`
consists of the forms `relativeGammaTermExponent SQ SR' R λ_j λ'_{j'}` (`SR ⊆ SR' ⊆ SQ`), such
that for every `X ∈ 𝔞_0` the function

`m ↦ (∑_{δ ∈ R(F) \ Q(F)} Λ^{T₁,R} φ(δ ι(m) g) · Γ'^Q_R(H_0(δ ι(m) g) − T₁, X)) · conj(ψ(ι(m) g))`

is integrable on `M_Q(F) \ M_Q(𝔸)¹` and its integral is `P(X)`.

## Imports

- `Langlands.Global.AdelicRelativeTruncationGammaTermPolyExpReduction`, for the implication
  `relativeTruncationGammaTermPolyExp_of_integrable : RelativeTruncationGammaTermIntegrableStatement
  → RelativeTruncationGammaTermPolyExpStatement`;
- `Langlands.Global.AdelicRelativeTruncationGammaTermIntegrableProof`, for the theorem
  `relativeTruncationGammaTermIntegrable : RelativeTruncationGammaTermIntegrableStatement`, the
  integrability of the unfolded Levi integrand `m ↦ Λ^{T₁,R} φ(ι(m) g) Γ'^Q_R(H_0(ι(m) g) − T₁, X)
  conj(ψ(ι(m) g))` on `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` beyond a threshold.

## Proof

The theorem is the term

`relativeTruncationGammaTermPolyExp_of_integrable relativeTruncationGammaTermIntegrable`.

The implication is proved in the module
`Langlands.Global.AdelicRelativeTruncationGammaTermPolyExpReduction` (see its Markdown page). It
keeps the threshold of the integrability statement and takes the budget
`l = 2^{|Δ_0|} b² (b² 2^{|Δ_0|} (2n + 1) + 1)`. Its argument, in outline:

1. **Haar measure.** `μ_M` is a positive multiple `s` of the canonical Haar measure, and the quotient
   measure of `s μ` is `s` times that of `μ` (`LeftCosetSpace.discreteQuotientMeasure_smul`).
2. **The unfolded integral.** `ArthurTruncation.leviIntegral_mem_polyExpSpace` (module
   `Langlands.Global.AdelicRelativeTruncationGammaTermAssembly`) shows that, given the integrability
   from the hypothesis, the unfolded integral over `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` is, as a function of
   `X`, in a finite-dimensional space of polynomial exponential functions with the exponents
   `relativeGammaTermExponent`. The integral is computed in the relative Iwasawa coordinates
   `n b m k` of `M_Q(𝔸)¹`: integration over `n` replaces `ψ` by its constant term `ψ_R`; the
   integral over `b ∈ A_R^Q` is written in the coroot coordinates of `𝔞_R^Q`
   (`AdelicRelativeTruncationGammaTermCoordinates`, `AdelicRelativeTruncationGammaTermConeFit`). There
   `Γ'^Q_R(H, X) = ∏_{α ∈ SQ ∖ SR} ([α(H_R) > 0] − [ϖ_α^Q(H − X) > 0])` (`gammaPrime_eq_prod`, modules
   `Langlands.LinearAlgebra.ArthurCombinatoricsGamma` and `ArthurTruncationGammaExpansion`), so the
   product expands pointwise into a signed sum of indicators of translated simplicial cones.
   The proof treats each pair of constant-term summands with the entire cutoff in its integral.
   In a common convergence chamber it integrates the cones separately. The identity theorem
   continues the resulting closed form to exponents with nonvanishing denominators. For
   degenerate exponents, the combined cutoff has bounded relative support, which gives
   pointwise convergence of the integrals as the exponent is perturbed back to its original
   value. Lapid's Lemma 1 preserves the degree-and-multiplicity bound along this limit, and
   intersecting the shrinking compact exponent sets yields the prescribed exponents. Thus
   the integral of the combined expression is polynomial exponential in `X` for every
   exponent (`Langlands.Analysis.ConeIntegralPolynomialExponential`,
   `AdelicRelativeTruncationGammaTermSplitIntegral`). The finite-dimensional space is closed
   under the remaining integration over `(m, k)`. `isPolyExpWithin_of_mem_polyExpSpace` (module
   `Langlands.Analysis.PolynomialExponentialSpace`) then gives a function in `PE_{≤ l}(A)`.
3. **Unfolding.** `ArthurTruncation.integral_relativeCosets_unfold` (module
   `Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding`) turns the pairing on
   `M_Q(F) \ M_Q(𝔸)¹` of the sum over `R(F) \ Q(F)` into the unfolded integral over
   `(R ∩ M_Q)(F) \ M_Q(𝔸)¹`, with integrability and equality of the integrals.

## Sources

- J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) 114 (1981), 1–74, registered
  as `arthur-1981-trace-formula-invariant-form` (PDF page = printed page). The unnumbered
  shifted-cutoff identity on p. 13 defines `Γ'_Q(H, X)` by inversion. Equation (2.1)
  gives the alternating sum. Lemma 2.1 on p. 14 bounds the support of `H ↦ Γ'_P(H, X)` on
  `𝔞_P/𝔞_G`. Lemma 2.2 on pp. 15–16 computes the regular Fourier transform on that space
  using a sum of exponentials in `X_Q` times rational functions of the exponent. The limit
  at zero gives the polynomial integral of the cutoff on p. 16. The trace-kernel
  substitution, rational-coset regrouping and Iwasawa integration appear on pp. 16–17.
  The proof adapts these steps to a form pairing and uses polynomial weights from the
  constant terms.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
  Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9): §4,
  pp. 315–316, the classes `PE_{≤ l}(A)` of polynomial exponential functions and Lemma 1
  on p. 316 for the passage to the limit. The pairing enters the proof of formula (11),
  p. 321.
