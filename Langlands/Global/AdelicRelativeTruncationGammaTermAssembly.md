# The Levi pairing of a `Γ'` term is polynomial exponential

Module `Langlands.Global.AdelicRelativeTruncationGammaTermAssembly`, namespace
`Langlands.Global.ArthurTruncation`.

Let `R ⊆ Q` be standard parabolic subgroups of the canonical standard parabolic family
`𝓕 = StandardParabolicFamily.ofMaximalSplitTorus` (`Δ_0^R = SR ⊆ SQ = Δ_0^Q`). Let `ι : M_Q → G` be the
Levi embedding and `Λ_R` the norm-one rational points of the parabolic `R ∩ M_Q` of `M_Q`. This module
computes the integral over `Λ_R \ M_Q(𝔸)¹` of
`m ↦ Λ^{T,R} φ(ι(m) g) Γ'^Q_R(H_0(ι(m) g) − T, X) conj(ψ(ι(m) g))`
as a function of `X`. The proof adapts the Iwasawa integration in Arthur's trace-kernel
calculation (1981, *The trace formula in invariant form*, §2, pp. 16–17) and uses the
polynomial-weight version of his cone transform (Lemma 2.2, pp. 15–16).

## Exponents

* `GammaTermExponentIndex SR SQ k k'`: the index set of pairs `(SR', (j, j'))` with
  `SR ⊆ SR' ⊆ SQ`, `j < k`, `j' < k'`.
* `gammaTermExponents`: the forms `relativeGammaTermExponent SQ SR' R λ_j λ'_{j'}` indexed by it.
* `range_gammaTermExponents`: their range is the exponent set of
  `RelativeTruncationGammaTermPolyExpStatement`.
* `card_gammaTermExponentIndex_le`: there are at most `2^{|SQ|} k k'` of them.

## Steps

* `splitIntegral_mem_polyExpSpace`: the split integral of `splitIntegral_isPolyExpWithin` (module
  `Langlands.Global.AdelicRelativeTruncationGammaTermSplitIntegral`) lies in the finite-dimensional space
  `polyExpSpace` of the exponents `gammaTermExponents` with degrees at most `k k' 2^{|SQ ∖ SR|} (2n + 1)`
  (`mem_polyExpSpace_of_isPolyExpWithin`).
* `integral_shellRadical_gammaTerm`: in the relative Iwasawa coordinates `((n, (b, m)), k) ↦ n b m k` of
  `M_Q(𝔸)¹` (`shellGroupCoordinates` of the module `Langlands.Global.AdelicRelativeTruncationGammaTermCoordinates`,
  Library `normOneRelativeParabolicGroupCoordinates_val`), the integral
  over `n` in a fundamental domain of `U_{R,Q}(F)` in `U_{R,Q}(𝔸)` replaces `ψ` by `ψ_R` at
  `ι(b) ι(m) ι(k) g` (`setIntegral_intrinsicRadical_gammaTerm`).
* `integral_shellSplit_eq`: the integral over `b` against `da` with the modular density is `c` times the
  integral over `x ∈ ℝ^{SQ ∖ SR}` of `splitIntegral_isPolyExpWithin`. Here `da` is the image of `c` times
  Lebesgue measure under the coroot coordinates (`integral_relativePositive_eq_coroot`). The coordinates
  are reindexed by `intrinsicRelativeSimpleRootsEquiv`; Lebesgue measure is invariant under this
  reindexing (`volume_measurePreserving_piCongrLeft`).
* `leviIntegral_mem_polyExpSpace`: **let `φ`, `ψ` be continuous and left invariant under
  `Q(F) U_Q(𝔸)`, with `φ_R = ∑_{j < k} f_j` and `ψ_R = ∑_{j' < k'} f'_{j'}` (polynomial orbits of degree
  at most `n`, exponents `λ_j`, `λ'_{j'}`), and `g ∈ G(𝔸)`. If for every `X` the integrand above is
  integrable on `Λ_R \ M_Q(𝔸)¹` for the quotient of the Haar measure (`haarQuotientMeasure`), then
  `X ↦ ∫` lies in `polyExpSpace (gammaTermExponents …) (k k' 2^{|SQ ∖ SR|} (2n + 1))`.** The proof proceeds
  as follows. Take an Iwasawa compact subgroup `K'` of `M_Q` for its minimal standard parabolic (Library
  `parabolicIwasawaStatement`). Write the integral in the shell coordinates of the intrinsic family of
  `M_Q` at `R ∩ M_Q` (`integral_parabolicQuotient_eq_shellCoordinates`). The integrand is measurable and
  left invariant under `Λ_R` (`relativeTruncation_mul_gammaPrime_rationalParabolic_mul`, and the
  invariance of `ψ` under `Q(F)`). Reorder the coordinates and integrate over `(b, n)` inside
  (`integral_eq_integral_shellReorder`). For almost every `(m, k)` the inner integral is the iterated
  integral over `b` and `n` (Fubini). By the two previous lemmas it is `c` times the split integral at
  `y = ι(m) ι(k) g`, which lies in the finite-dimensional space for every `(m, k)`. The outer integral
  stays in this space by the Library lemma `InductionStages.integral_mem`: a pointwise integral of a
  family in a finite-dimensional space of functions stays in that space. The integrability of the
  outer integrand comes from Fubini.
