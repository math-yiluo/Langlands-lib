# The inner product of truncated forms as an alternating sum of regularized integrals: proof

Module `Langlands.Global.AdelicRegularizedTruncatedInnerProductAlternatingSum`.

Lapid's Lemma 5 (1) expresses the inner product of two truncated automorphic forms on
`G(F) \ G(𝔸)¹` as the alternating sum, over the standard parabolic subgroups `P`, of the
regularized integrals `I_P(φ_P, ψ_P, τ̂_P, T, ω)` of their constant terms. The proposition
`RegularizedTruncatedInnerProductAlternatingSumStatement` of the module
`Langlands.Global.AdelicRegularizedTruncatedInnerProductAlternatingSumStatement` states it at
every point `ω₀` where all the regularized integrals have a value, for `T` beyond a threshold.
This module proves it from the rapid decay of relative truncations:

* `ArthurTruncation.regularizedTruncatedInnerProductAlternatingSum_of_rapidDecay`:
  `RelativeTruncationRapidDecayStatement → RegularizedTruncatedInnerProductAlternatingSumStatement`.

The hypothesis is the rapid decay of relatively truncated forms on Siegel sets (Arthur 2005,
Proposition 13.2(a), for the Levi subgroups), a proposition of the module
`Langlands.Global.AdelicRelativeTruncationRapidDecayStatement`; this module does not prove it. It
enters only through the convergence of the integrals defining the `I_P` for `Re ω` in a cone
(`exists_integrable_twistedPairingIntegrand`, module
`Langlands.Global.AdelicTwistedPairingConvergence`).

Throughout, `Δ_0` is the set of simple relative roots (`simpleFinset ν hG hi` as a finite set),
`𝓕` is the canonical standard parabolic family
`StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`, a standard parabolic subgroup `P` is
given by `SP = Δ_0^P ⊆ Δ_0` with index `𝓕.finsetIndex SP`, `φ_P = 𝓕.constantTerm (𝓕.finsetIndex SP) φ`
is the constant term along `P`, `H_0 = height hi hK hρ`, and `H ↦ H_Q` is
`ArthurRelative.levelProjection`. The integrand of the `Q`-term of `I_P(φ, ψ, τ̂_P, T, ω)` is

`Λ^{T,Q}φ(x) · conj(Λ^{T,Q}ψ(x)) · e^{⟨ω, H_Q(x)⟩} · τ_Q^P(H_0(x) − T) · τ̂_P(H_0(x) − T)`

(`twistedPairingIntegrand`), `I_P(φ, ψ, τ̂_P, T, ω)` is the sum over `Q ⊆ P` of its integrals over
`Q(F) \ G(𝔸)¹` (`twistedTruncatedInnerProduct`), and the regularized value at `ω₀` is
`regularizedTruncatedInnerProduct`, all of the module
`Langlands.Global.AdelicRegularizedTruncatedInnerProduct`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay
  Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (PDF page = printed page + 9):
  - Lemma 5 (1), printed p.321, with the sentence "This first part is proved exactly as Lemma 4
    using (8), (9) and the fact that `Λ^T` is a projection";
  - Lemma 4 and its proof, printed p.319: when `Re ω` is sufficiently regular in the negative
    Weyl chamber the left-hand side is a double sum over `R ⊆ P` of integrals over
    `R(F) \ G(𝔸)¹`, and "interchanging the sum, and using the relation (9), we get the required
    statement";
  - relation (9), printed p.317, Langlands' combinatorial lemma:
    `∑_{P ⊇ R} (−1)^{dim 𝔞_P^G} τ_R^P τ̂_P` is `1` if `R = G` and `0` otherwise.
- J. Arthur, *A trace formula for reductive groups I* (1978), registered as
  `arthur-1978-trace-formula-reductive-groups-I`, the remark after Corollary 6.2, printed p.940:
  the vanishing in (9) for `R ≠ G`. The module `Langlands.LinearAlgebra.ArthurCombinatoricsSigma`
  proves its relative form, with a standard parabolic subgroup `P ⊋ R` in place of `G`, for root
  systems (`tauTauHatVanishingStatement`, from `tauTauHat_sum_eq_sigma` and
  `sigma_self_eq_zero`).

The Lean proof follows the proof of Lemma 4: convergence in a cone, interchange of the sums,
relation (9), and the uniqueness of the continuation. It also uses that the relative truncation
of a constant term `φ_P` along `Q ⊆ P` is that of `φ`, which holds by the transitivity of constant
terms. It does not use Lapid's identity (8) or the fact that `Λ^T` is a projection: in
`twistedPairingIntegrand` both forms are truncated, so the term `Q = P = G` is already the
integrand `Λ^T φ · conj(Λ^T ψ)` of the right-hand side.

## The vanishing identity for `τ_Q^P τ̂_P`

`ArthurRelative.sum_tau_mul_tauHat` (namespace `Langlands.GroupScheme.ArthurRelative`): for
finite sets `SQ ⊆ SP ⊆ Δ_0` and `H ∈ 𝔞_0`,

`∑_{SQ ⊆ SR ⊆ SP} (−1)^{|SP| − |SR|} τ_Q^R(H) τ̂_R^P(H) = 1` if `SQ = SP`, and `0` otherwise,

as an identity of complex numbers. The functions `ArthurRelative.tau` and `ArthurRelative.tauHat`
are the functions `ArthurCombinatorics.tau`, `ArthurCombinatorics.tauHat` of the relative root
system (`rootPairing hG hi D`) at the index sets `standardIndex hG hi ν S` and at the point
`toCorootSpan hG hi D H`. The proof reindexes the sum by `SR ↦ standardIndex hG hi ν SR`, a
bijection from the sets `SQ ⊆ SR ⊆ SP` to the index sets between `standardIndex … SQ` and
`standardIndex … SP` whose inverse takes the image under the inclusion of the indivisible roots
into the character lattice (the private lemma `map_standardIndex_val`); it preserves
cardinalities, so the signs agree. For `SQ = SP` the sum has the single term
`τ_Q^Q(H) τ̂_Q^Q(H) = 1` (`ArthurCombinatorics.tau_self`, `tauHat_self`). For `SQ ≠ SP` the
index sets differ, the sum is `(−1)^{|SP ∖ SQ|} σ_Q^Q(H)` with `σ` taken relative to `P`
(`ArthurCombinatorics.tauTauHat_sum_eq_sigma`), and `σ_Q^Q = 0`
(`ArthurCombinatorics.sigma_self_eq_zero`). The integer identity is then cast to `ℂ`.

Lapid's relation (9) is the case `SP = Δ_0`.

## Relative truncations of constant terms

The remaining lemmas are in the namespace `Langlands.Global.ArthurTruncation`.

* `relativeTruncation_familyConstantTerm_of_rational`: for `SQ ⊆ SP ⊆ Δ_0` and a continuous left
  `G(F)`-invariant `φ`, `Λ^{T,Q}(φ_P) = Λ^{T,Q}φ`. The operator `Λ^{T,Q}`
  (`relativeTruncation … SQ`) only involves the constant terms along the standard parabolic
  subgroups `R ⊆ Q`. These constant terms (`ArthurTruncation.constantTerm`) are the constant terms
  of the family `𝓕` (`constantTerm_eq_standardFamily_constantTerm`, module
  `Langlands.Global.AdelicTwistedPairingCone`), and `(φ_P)_R = φ_R` for `R ⊆ P` by the
  transitivity of constant terms
  (`StandardParabolicFamily.constantTerm_constantTerm_of_le_of_rationalParabolicInvariant`, which
  needs `φ` continuous and left invariant under `P(F)`).
* `twistedPairingIntegrand_familyConstantTerm_of_rational`: hence, for continuous left
  `G(F)`-invariant `φ`, `ψ` and `SQ ⊆ SP ⊆ Δ_0`, the integrand of the `Q`-term of
  `I_P(φ_P, ψ_P, τ̂_P, T, ω)` is the integrand formed with `φ`, `ψ` themselves.

The module `Langlands.Global.AdelicTwistedPairingCone` has the companion statement
`relativeTruncation_familyConstantTerm` (`Λ^{T,Q}(φ_Q) = Λ^{T,Q}φ` for a form `φ` on
`P(F) U_P(𝔸) \ G(𝔸)`); here the form is on `G(F) \ G(𝔸)` and the constant term is along the larger
subgroup `P`.

## The alternating sum of the integrands

`sum_twistedPairingIntegrand_eq`: for `SQ ⊆ Δ_0`, arbitrary functions `φ`, `ψ` and `x ∈ G(𝔸)`,

`∑_{SQ ⊆ SP ⊆ Δ_0} (−1)^{|Δ_0| − |SP|} · integrand_{Q,P}(x)`

is the integrand for `Q = P = G` at `x` if `SQ = Δ_0`, and `0` otherwise. The factor
`Λ^{T,Q}φ(x) · conj(Λ^{T,Q}ψ(x)) · e^{⟨ω, H_Q(x)⟩}` does not depend on `P`; what remains is the sum
of `sum_tau_mul_tauHat` for the pair `SQ ⊆ Δ_0` at `H = H_0(x) − T`. When `SQ = Δ_0`,
`τ_G^G = τ̂_G^G = 1`.

## The term `Q = P = G`

* `levelProjection_simpleRelativeRoots_height_of_normOne`: `H_G(x) = 0` for `x ∈ G(𝔸)¹`. The
  height of a norm-one point lies in the real span of the coroots
  (`height_mem_realCorootSpan_of_normOne`, module
  `Langlands.Global.AdelicCharacteristicRegionCovering`). Its projection `H_G` lies in
  `𝔞_G`, the common kernel of the relative roots (`ArthurRelative.levelProjection_mem_rootAnnihilator`,
  `ArthurRelative.aSpace_simpleRelativeRoots`), and also in the span of the coroots, by the formula
  `ArthurRelative.levelProjection_eq` for a point of that span. The two subspaces are complementary
  (`ArthurRelative.isCompl_relativeCentralDirections`), so `H_G(x) = 0`.
* `twistedPairingIntegrand_simpleFinset_of_normOne`: for left `G(F)`-invariant `φ`, `ψ` and
  `x ∈ G(𝔸)¹`, the integrand for `Q = P = G` at `x` is `Λ^T φ(x) · conj(Λ^T ψ(x))`, where `Λ^T` is
  `normOneTruncation` applied to the restrictions of `φ`, `ψ` to `G(𝔸)¹`. Indeed
  `Λ^{T,G} = Λ^T` (`relativeTruncation_simpleFinset`, module
  `Langlands.Global.ArthurRelativeTruncationFull`), the truncation on `G(𝔸)¹` of a restriction is
  the restriction of the truncation (`normOneTruncation_restrict`), `e^{⟨ω, H_G(x)⟩} = 1` by the
  previous lemma, and `τ_G^G = τ̂_G^G = 1`.
* `parabolicNormOneSubgroup_simpleRelativeRoots`: for the full set of simple roots the subgroup
  `P(F) ∩ G(𝔸)¹` (`parabolicNormOneSubgroup i ν Δ_0`) is `G(F) ∩ G(𝔸)¹`
  (`rationalNormOneSubgroup F G`), because `P(F) = G(F)`
  (`parabolicRationalSubgroup_full_eq_top`).
* `integral_parabolicNormOneQuotient_simpleFinset`: hence for every measure `μ₁` on `G(𝔸)¹` and
  every function `f` on `G(𝔸)¹`, the integral of `q ↦ f(q.out)` over `P(F) \ G(𝔸)¹` for the full
  set of simple roots (`parabolicNormOneQuotientMeasure`) is its integral over `G(F) \ G(𝔸)¹` for
  the quotient measure of `μ₁` used in the statement. After the two subgroups are identified the
  two sides are the same expression.

## The identity

`sum_regularizedTruncatedInnerProduct_eq_integral` is Lemma 5 (1) for a fixed truncation parameter
`T` satisfying the hypothesis `hLG`: for every `SQ ⊆ Δ_0`, every automorphic form on
`Q(F) U_Q(𝔸) \ G(𝔸)` has the rapid decay at translates of positive torus points that
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay` (module
`Langlands.Global.AdelicRelativeTruncationTorusTranslateDecay`) asserts. Let `φ`, `ψ` be automorphic
forms on `G(F) \ G(𝔸)` (`𝓕.IsAutomorphicOn hsmooth Kinf rho 𝓕.top`), let `μ₁` be a Haar measure on
`G(𝔸)¹`, and let `ω₀` be a point at which, for every `SP ⊆ Δ_0`, the continuation of
`I_P(φ_P, ψ_P, τ̂_P, T, ·)` has a value (`HasRegularizedTruncatedInnerProduct`). Then

`∑_{SP ⊆ Δ_0} (−1)^{|Δ_0| − |SP|} I_P(φ_P, ψ_P, τ̂_P, T, ω₀) = ∫_{G(F) \ G(𝔸)¹} Λ^T φ · conj(Λ^T ψ)`,

the left-hand side formed with the regularized values. The steps:

1. *Forms.* `φ`, `ψ` are continuous and left `G(F)`-invariant
   (`StandardParabolicFamily.isAutomorphicOn_top_iff`), and for every `SP ⊆ Δ_0` the constant
   terms `φ_P`, `ψ_P` are automorphic forms on `P(F) U_P(𝔸) \ G(𝔸)` (Library theorem
   `constantTermAutomorphy`).
2. *A common cone of convergence.* For each pair `SQ ⊆ SP ⊆ Δ_0`,
   `exists_integrable_twistedPairingIntegrand` applied to `φ_P`, `ψ_P` gives `C(SP, SQ) ≥ 0` such
   that the integrand of the `Q`-term of `I_P(φ_P, ψ_P, τ̂_P, T, ω)` is integrable on
   `Q(F) \ G(𝔸)¹` for every `ω ∈ negativeCorootParameters ν D (C(SP, SQ))`, that is, whenever
   `Re ⟨ω, α^∨⟩ < −C(SP, SQ)` for all `α ∈ Δ_0`. Let `C_max` bound these finitely many constants
   and `W = negativeCorootParameters ν D (max C_max 0)`. It is nonempty, its preimage under every
   complex linear isomorphism `ℂ^n ≃ 𝔞_{0,ℂ}^*` is open
   (`negativeCorootParameters_nonempty`, `isOpen_preimage_negativeCorootParameters`), and for
   `ω ∈ W` all the integrals defining all the `I_P(φ_P, ψ_P, τ̂_P, T, ω)` converge absolutely.
3. *The identity on the cone.* Let `ω ∈ W`. By
   `twistedPairingIntegrand_familyConstantTerm_of_rational` the constant terms drop out of the
   integrands. The alternating sum of the integrals `twistedTruncatedInnerProduct` is a double
   sum over the pairs `SQ ⊆ SP`; exchanging the two sums (`Finset.sum_comm'`) gives, for each
   `SQ`, the sum over `SP ⊇ SQ` of integrals over the same space `Q(F) \ G(𝔸)¹`. Each integrand
   is integrable, so the finite sum is the integral of the sum (`integral_finsetSum`), and by
   `sum_twistedPairingIntegrand_eq` the summed integrand is `0` unless `SQ = Δ_0`. The remaining
   term is the integral over `P(F) \ G(𝔸)¹` for the full set of simple roots of the integrand for
   `Q = P = G`. By `integral_parabolicNormOneQuotient_simpleFinset` it is an integral over
   `G(F) \ G(𝔸)¹`, and by `twistedPairingIntegrand_simpleFinset_of_normOne` its integrand is
   `Λ^T φ · conj(Λ^T ψ)`. So for `ω ∈ W` the alternating sum of the integrals is the right-hand
   side `c`, which does not depend on `ω`.
4. *Continuation.* Let `v_P` be the given value at `ω₀` of the continuation of
   `I_P(φ_P, ψ_P, τ̂_P, T, ·)`; it is the regularized value
   (`regularizedTruncatedInnerProduct_eq`, module
   `Langlands.Global.AdelicRegularizedTruncatedInnerProductBasic`). Each
   `ω ↦ I_P(φ_P, ψ_P, τ̂_P, T, ω)` is holomorphic on its convex region of absolute convergence
   (`isConvexHolomorphicOn_twistedTruncatedInnerProduct`), and the constant function `c` agrees on
   `W` with the alternating sum of these functions. By `hasContinuationValue_sum` (module
   `Langlands.Analysis.Meromorphic.TwistedIntegralContinuation`),
   `∑_P (−1)^{|Δ_0| − |SP|} v_P` is a continuation value at `ω₀` of the constant function `c` from
   the region `𝔞_{0,ℂ}^*`. The constant function is holomorphic on that region, so `c` is also a
   continuation value at `ω₀` (`HasContinuationValue.of_mem_isOpen`), and the two values agree
   (`HasContinuationValue.unique`).

## The statement

`regularizedTruncatedInnerProductAlternatingSum_of_rapidDecay` fixes the data of
`RegularizedTruncatedInnerProductAlternatingSumStatement`. The threshold `c₀` is the one of
`relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay`, which derives from
`RelativeTruncationRapidDecayStatement` the hypothesis `hLG` for every `SQ ⊆ Δ_0` and every `T`
with `c₀ < α(T)` for all `α ∈ Δ_0`. For such a `T`, forms `φ`, `ψ` and a point `ω₀` as in the
statement, the conclusion is `sum_regularizedTruncatedInnerProduct_eq_integral`.
