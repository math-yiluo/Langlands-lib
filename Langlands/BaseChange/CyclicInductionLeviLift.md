# Proof: `κ`-lifts on a block Levi subgroup

Module `Langlands.BaseChange.CyclicInductionLeviLift`. The theorem
`Langlands.BaseChange.cyclicInductionLeviLift` proves
[`CyclicInductionLeviLiftStatement`](CyclicInductionLeviLiftStatement.md) at all of its universe
parameters `{u, v, uV, uW}`: if for every block `a` of a block shape `B = (m₁, …, m_r)` of `m`
the admissible representation `π_a` of `GL_{m_a d}(F)` is a `κ`-lift of the admissible
representation `τ_a` of `GL_{m_a}(E)` with operator `A_a` and constant `c_a` (`IsKappaLift`),
then for Haar measures `μG` on `M_G = ∏_a GL_{m_a d}(F)` and `μH` on `M_H = ∏_a GL_{m_a}(E)`
and test functions `ψ` on `M_G` and `g` on `M_H` with the support conditions of the statement
and matching `κ`-orbital integrals (`LeviKappaMatchAt`),

`tr((π₁ ⊗ ⋯ ⊗ π_r)(ψ) ∘ (A₁ ⊗ ⋯ ⊗ A_r)) = c₁ ⋯ c_r · tr (τ₁ ⊗ ⋯ ⊗ τ_r)(g)`.

No irreducibility of the `π_a`, the `τ_a` or their tensor products is used. The proof follows
the outline in "Why the statement holds" of the statement's page. It uses the modules
`Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition`,
`Langlands.TraceFormula.PiQuotientMeasure` and `Langlands.TraceFormula.PiOrbitalProductFormula`.

## Auxiliary results in this module

- `integrable_orbitFunction_of_isRegularSemisimple`,
  `integrable_weightedOrbitFunction_of_isRegularSemisimple`: at a regular semisimple `γ` of
  `GL_n(K)`, the orbit function of a Schwartz–Bruhat function, also weighted by a continuous
  character trivial on the centralizer, is integrable for every quotient measure finite on
  compact sets. The orbit function is continuous with compact support by
  `regularSemisimpleOrbitFunction_eq_comp` and `hasCompactSupport_regularSemisimpleOrbitFunction`
  (`Langlands.BaseChange.RegularSemisimpleOrbit`); the weighted one is bounded by it in norm.
- `kappaOrbitalIntegral_eq_zero_of_forall`: the `κ`-orbital integral of the zero function is `0`.
- `IsKappaLift.trace_eq`: the trace identity of a `κ`-lift for arbitrary measurable structures
  that are Borel (they are then equal to the Borel structures used in `IsKappaLift`).
- `IsKappaLift.distribution_eq_zero`: if `π` is a `κ`-lift of `τ`, then `tr τ(f) = 0` for every
  test function `f` on `GL_m(E)` supported in the elements with regular semisimple restriction
  whose orbital integrals vanish at all such elements for all compatible quotient measures.
  Indeed `0` and `f` then match, so the lift gives `0 = c · tr τ(f)`, and `c ≠ 0`.
- `isOpen_setOf_restriction_isRegularSemisimple`: the elements of `GL_m(E)` with regular
  semisimple restriction form an open set (`isOpen_regularSemisimple` and continuity of
  `restrictionEmbedding`).
- `exists_restrictionCentralizer_measure`: let `γ ∈ GL_m(E)` be such that
  `restrictionEmbedding b m γ` is regular semisimple (hypothesis `hγ`). Then transporting a right
  Haar measure `τ` on the centralizer of `γ` along `restrictionCentralizerEquiv b γ hγ` (module
  `Langlands.BaseChange.CyclicInductionRestriction`) gives a right Haar measure `τG` on the
  centralizer of `restrictionEmbedding b m γ` in `GL_{md}(F)`, and the two images in
  `GL_{md}(F)` agree: the image of `τ` under `restrictionEmbedding b m` is the image of `τG`
  under the inclusion. Regular semisimplicity is needed: for `m = 1`, `d > 1` and `γ = 1` the
  image of the centralizer `Eˣ` is a proper closed subgroup of the centralizer `GL_d(F)` of the
  restriction, and no right Haar measure on `GL_d(F)` has the same image as a Haar measure on
  `Eˣ`.
- `leviKappaCharacter_apply`, `leviKappaCharacter_coe`: `κ(det x) = ∏_a κ(det x_a)` on a block
  Levi subgroup, by `Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding`.
  `leviKappaCharacter_trivial_iff`: `κ ∘ det` is trivial on the centralizer of `x` if and only if
  it is trivial on the centralizer of every block `x_a`.
- `leviKappaOrbitalIntegral_smul_measure`, `orbitalIntegral_smul_measure`: rescaling the quotient
  measure by `r ≥ 0` rescales the orbital integrals by `r`.
- `leviKappaOrbitalIntegral_sum`: for continuous `κ`, at `x ∈ M` with regular semisimple
  blocks, for a quotient measure `ν` that `piCentralizerQuotientHomeomorph x` carries to a
  product `∏_a ν'_a` of σ-finite block quotient measures finite on compact sets, the
  `κ`-orbital integral on `M` of
  `Σ_j c_j ⊗_a g_{j,a}` is `Σ_j c_j ∏_a Λ_κ(g_{j,a}, x_a)`. When `κ ∘ det` is trivial on every
  block centralizer this is `weightedOrbitalIntegral_piTensor` with linearity; otherwise both
  sides vanish, the left one by `leviKappaCharacter_trivial_iff`.
- `sigmaFinite_leftQuotient`, `sigmaFinite_map_subtypeVal`, `schwartzBruhat_sum_smul_apply`:
  σ-finiteness of measures finite on compacts on coset spaces and of images of Haar measures on
  closed subgroups, in second-countable locally compact groups; evaluation of finite linear
  combinations of test functions.
- `distribution_external_piTensor`: the character of a finite external tensor product on a pure
  tensor `⊗_i f_i` is the product of the factor characters, the case of identity operators in
  `twistedDistribution_external_piTensor` (`Langlands.BaseChange.ExternalTensorTwistedCharacter`).
- The private lemma `sum_prod_zero_of_factor_detection` is multilinear algebra: let `T_i` be sets
  of linear functionals on modules `V_i` (`i` in a finite type) and `O_i` linear functionals
  such that `O_i v = 0` whenever `t v = 0` for all `t ∈ T_i`. If
  `Σ_j c_j ∏_i t_i(f_{j,i}) = 0` for all choices `t_i ∈ T_i`, then
  `Σ_j c_j ∏_i O_i(f_{j,i}) = 0`. The proof replaces `t_i` by `O_i` on a growing set `J` of
  coordinates: for a new coordinate `i`, the vector
  `v = Σ_j (c_j ∏_{k ≠ i} t_k(f_{j,k})) f_{j,i}` is killed by every functional of `T_i` by the
  induction hypothesis, hence by `O_i`.
- `sum_prod_orbitalIntegral_eq_zero`: for `h = Σ_j c_j ⊗_a k_{j,a}` on `M_H`, `γ ∈ M_H` with
  regular semisimple restricted blocks, right Haar measures `τ'_a` on the block centralizers and
  quotient measures `ν'_a` compatible with `(μH_a, τ'_a)`: if the orbital integral of `h` at `γ`
  vanishes for every right Haar measure on the centralizer of `γ` with image
  `∏_a τ'_a` and every compatible quotient measure carried to `∏_a ν'_a`, then
  `Σ_j c_j ∏_a Λ(k_{j,a}, γ_a) = 0`. Such measures exist by `exists_compatible_piLeftQuotient`,
  and `orbitalIntegral_piTensor` with `integrable_twistedOrbitFunction_pi` evaluates the orbital
  integral of `h`.
- `distribution_pi_eq_zero_of_orbitalIntegral_eq_zero`: if every `π_a` is a `κ`-lift of `τ_a`,
  then `tr (⊗_a τ_a)(h) = 0`, for the product of Haar measures `μH_a` on the blocks, for every
  test function `h` on `M_H` supported in the elements whose blocks have regular semisimple
  restrictions and whose orbital integrals vanish at all such `γ` for all quotient measures built
  from block data as above. By `exists_piTensor_decomposition_of_support`,
  `h = Σ_j c_j ⊗_a k_{j,a}` with each `k_{j,a}` in the submodule `supportedIn S_a` of functions
  supported in the set `S_a` of elements of `GL_{m_a}(E)` with regular semisimple restriction,
  and `tr (⊗_a τ_a)(h) = Σ_j c_j ∏_a tr τ_a(k_{j,a})` by `distribution_external_piTensor`.
  Apply `sum_prod_zero_of_factor_detection` on the modules `supportedIn S_a`, with `T_a` the
  orbital-integral functionals at elements of `S_a` for compatible quotient measures and `O_a`
  the character of `τ_a`. Its first hypothesis is `sum_prod_orbitalIntegral_eq_zero` at the
  element `γ = (γ_a)` assembled from the chosen block points, and its second is
  `IsKappaLift.distribution_eq_zero`.

## Proof of the main theorem

`cyclicInductionLeviLift` introduces the Borel σ-algebras of the statement and applies
`cyclicInductionLeviLift_aux`, which allows any Borel measurable structures. Its proof:

1. *Measures.* The Borel structures on `M_G` and `M_H` are the product structures
   (`Pi.borelSpace`, the blocks being second countable). Choose Haar measures `μG_a`, `μH_a` on
   the blocks; they are right invariant (`generalLinear_isMulRightInvariant`). The product
   measures are Haar measures on `M_G` and `M_H`, so `μG = α ∏_a μG_a` and `μH = β ∏_a μH_a` with
   `α, β > 0` (Mathlib's `Measure.isMulLeftInvariant_eq_smul` and `haarScalarFactor`).
2. *Transfer of `ψ`.* By `exists_piTensor_decomposition_of_support` with the open regular
   semisimple sets of the blocks (`isOpen_regularSemisimple`), `ψ = Σ_f c_f ⊗_a ψ_{f,a}` with
   each `ψ_{f,a}` supported in the regular semisimple set of `GL_{m_a d}(F)`. The forward part of
   `cyclicInductionRegularTransfer` gives `g'_{f,a}` on `GL_{m_a}(E)`, supported in the elements
   with regular semisimple restriction, matching `ψ_{f,a}` for `(μG_a, μH_a)`
   (`AreKappaMatching`). Put `g'' = Σ_f c_f ⊗_a g'_{f,a}`.
3. *Trace side.* By `twistedDistribution_external_piTensor`, `distribution_external_piTensor` and
   the block `κ`-lifts (`IsKappaLift.trace_eq`), for the product measures
   `tr((⊗π_a)(ψ) ∘ (⊗A_a)) = (∏_a c_a) tr (⊗τ_a)(g'')`.
4. *Vanishing.* Let `h = β g - α g''`. It is supported in the elements of `M_H` whose blocks have
   regular semisimple restrictions, since `g` and every `g'_{f,a}` are. Let `γ` be such an
   element, with block data `τ'_a`, `ν'_a`, a right Haar measure `MH` on the centralizer of `γ`
   with image `∏_a τ'_a` and a quotient measure `ν` compatible with `(∏_a μH_a, MH)` carried to
   `∏_a ν'_a`. Write `γ' = leviRestriction b B hd γ ∈ M_G`, with blocks
   `γ'_a = restrictionEmbedding b m_a γ_a`. On the `M_G` side,
   `exists_restrictionCentralizer_measure` gives right Haar measures `τG_a` on the centralizers
   of the `γ'_a` whose images in `GL_{m_a d}(F)` are the images of the `τ'_a` under
   `restrictionEmbedding`, `compatibleMeasureExists` gives quotient measures `νG'_a` compatible with
   `(μG_a, τG_a)`, and `exists_compatible_piLeftQuotient` gives `MG` with image `∏_a τG_a` and a
   compatible `νG` carried to `∏_a νG'_a`. The images of `MH` under `leviRestriction` and of `MG`
   in `M_G` agree: both are the product of the common block images (`Measure.pi_map_pi`). Since `β ν` and `α νG` are
   compatible with `(μH, MH)` and `(μG, MG)` (`IsCompatible.smul_ambient`), `LeviKappaMatchAt`
   gives `(∏_a Δ_a(γ_a)) α Λ^{M_G}_κ(ψ, γ') = β Λ^{M_H}(g, γ)`. By
   `leviKappaOrbitalIntegral_sum`, `Λ^{M_G}_κ(ψ, γ') = Σ_f c_f ∏_a Λ_κ(ψ_{f,a}, γ'_a)`, and by
   `orbitalIntegral_piTensor` and the block matchings,
   `Λ^{M_H}(g'', γ) = (∏_a Δ_a(γ_a)) Σ_f c_f ∏_a Λ_κ(ψ_{f,a}, γ'_a)`. Hence
   `Λ^{M_H}(h, γ) = 0`, and `distribution_pi_eq_zero_of_orbitalIntegral_eq_zero` gives
   `β tr (⊗τ_a)(g) = α tr (⊗τ_a)(g'')` for the product measures.
5. *Conclusion.* Rescaling the measures (`twistedDistribution_smul_measure`,
   `distribution_smul_measure` in `Langlands.BaseChange.TraceDistributionHaarScaling`) and steps
   3 and 4 give
   `tr_{μG}((⊗π_a)(ψ) ∘ (⊗A_a)) = α (∏_a c_a) tr (⊗τ_a)(g'') = (∏_a c_a) β tr (⊗τ_a)(g)
   = (∏_a c_a) tr_{μH} (⊗τ_a)(g)`.

## Sources

Henniart–Herb, *Automorphic induction for GL(n)*, Duke Math. J. 78 (1995), §4.6, printed
p. 150, and Henniart–Lemaire, *Formules de caractères pour l'induction automorphe*, J. reine
angew. Math. 645 (2010), 3.7, printed pp. 58–59, use this Levi step in the proof that `κ`-lifts
commute with parabolic induction. The Lean proof implements the derivation described on the
statement's page; it does not follow the sources' character formulas.
