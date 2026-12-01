# The regularized inner product of truncated automorphic forms

Module `Langlands.Global.AdelicRegularizedTruncatedInnerProduct`, namespace
`Langlands.Global.ArthurTruncation`. It contains definitions and one small theorem
(`isDiscrete_parabolicNormOneSubgroup`). Imports:

- `Langlands.Global.ArthurNormOneTruncation`, for the relative truncation `relativeTruncation`,
  the height `height`, Arthur's characteristic functions `ArthurRelative.tau` and
  `ArthurRelative.tauHat`, the projections `ArthurRelative.levelProjection`, the subgroups
  `normOneSubgroup` (`G(𝔸)¹`) and `rationalNormOneSubgroup`, and `parabolicRationalImage`;
- `Langlands.Global.AdelicGroupHaarMeasure`, for the quotient measures
  `LeftCosetSpace.discreteQuotientMeasure` by discrete subgroups;
- `Langlands.Analysis.Meromorphic.LinearCoordinates`, for `IsMeromorphicInCoordinatesOn`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`), §5.2, printed p.320: for a standard parabolic `P`, a simplicial cone `C` of `𝔞_P^G`
  and automorphic forms `φ, ψ ∈ 𝒜_P`,
  `I_P(φ, ψ, χ_C, T, ω) = ∑_{Q ⊆ P} ∫_{Q \ G(𝔸)¹} Λ^{T,Q}φ(g) \overline{Λ^{T,Q}ψ(g)}
  e^{⟨ω, H_Q(g)⟩} τ_Q^P(H_Q(g) − T) χ_C(H_P(g) − T) dg`.
  Lapid states, for the global integral `I_G(φ, ψ, T, ω)` and then "as before" for these, that
  the integral converges for `Re ω` in a suitable cone and has a meromorphic continuation in `ω`
  with hyperplane singularities. Throughout, `T` is sufficiently regular in the positive Weyl
  chamber of `𝔞_0^G` (the convention fixed on printed p.318, just before Proposition 3). The
  continuation may be singular at a given `ω`: Lemma 5 (2), printed p.321, is stated "outside
  the singular hyperplanes", and Remark 1 on the same page gives square-integrable `φ` for which
  a term at `ω = 0` is not defined. §5.1, printed pp.318–319, has the analogous integrals
  `I_P(φ, χ_C, T, ω)` of one form; Lemma 5, printed p.321, uses `I_P(φ_P, ψ_P, τ̂_P, T, ω)` in
  its first part and is stated for every simplicial cone `C` in its second part. §2, printed
  pp.311–312, fixes the Haar measures (chosen compatibly with the Iwasawa decomposition) and the
  relative truncation operators.
- H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12
  (1999), 173–240, cited by Lapid in §5.2 for the regularized inner product.

Provenance: derived. The module implements Lapid's definition for the cone `χ_C = τ̂_P`, the
only cone used in his Lemma 5 (1), and makes "the value of the meromorphic continuation"
precise, as explained below.

## Definitions

Fix a number field `F`, `G`, a torus `T` with `i : T → G` and a cocharacter `ν`; standard
parabolic subgroups are indexed by subsets `J` of the simple relative roots, with
`Standard.parabolicHom i ν J : P_J → G`.

- `parabolicNormOneSubgroup i ν J`: the subgroup of `G(𝔸)¹` of rational points of `G` lying in
  the image of `P_J(F)` in `G(𝔸)`, i.e. `rationalNormOneSubgroup F G` intersected with the
  preimage of `parabolicRationalImage (Standard.parabolicHom i ν J)`. It is `P_J(F)` viewed
  inside `G(𝔸)¹` (rational points have norm one by the product formula).
- `isDiscrete_parabolicNormOneSubgroup`: it is discrete, as a subgroup of the discrete subgroup
  `rationalNormOneSubgroup F G` (`isDiscrete_rationalNormOneSubgroup`).
- `parabolicNormOneQuotientMeasure i ν J μ₁`: for a measure `μ₁` on `G(𝔸)¹`, the measure
  `LeftCosetSpace.discreteQuotientMeasure` on `P_J(F) \ G(𝔸)¹`, the push-forward of the
  restriction of `μ₁` to a chosen Borel fundamental domain. When `μ₁` is invariant under left
  translation by `P_J(F)`, in particular when `μ₁` is a Haar measure, the result does not depend
  on the fundamental domain (`LeftCosetSpace.discreteQuotientMeasure_eq`); for other measures it
  can.

Now fix also `hG`, `hi`, reflection data `D`, a subgroup `K` with `hK : IsIwasawaCompact …` for
the minimal standard parabolic, and `hρ`; write `H_0 = height hi hK hρ : G(𝔸) → 𝔞_0 = V T`.
For finite sets `SQ`, `SP` of characters, `Tp ∈ V T`, `ω : V T →ₗ[ℝ] ℂ` and functions `φ`, `ψ` on
`G(𝔸)`:

- `twistedPairingIntegrand hG hi D hK hρ SQ SP Tp ω φ ψ x` is
  `Λ^{T,Q}φ(x) · conj(Λ^{T,Q}ψ(x)) · exp(ω(H_Q(x))) · τ_Q^P(H_0(x) − T) · τ̂_P(H_0(x) − T)`, where
  `Λ^{T,Q} = relativeTruncation hG hi D hK hρ SQ Tp`, `H_Q(x)` is
  `ArthurRelative.levelProjection … SQ (H_0(x))`, `τ_Q^P = ArthurRelative.tau … SQ SP` and
  `τ̂_P = ArthurRelative.tauHat … SP (simpleRelativeRoots i ν)`. These characteristic functions
  only see the components of their argument in `𝔞_Q^P` and `𝔞_P^G` respectively, so they are
  Lapid's `τ_Q^P(H_Q(x) − T)` and `τ̂_P(H_P(x) − T)`. The Library's `relativeTruncation` gives
  the summand of `R ⊆ Q` Arthur's sign `(−1)^{dim 𝔞_R^Q}`, while Lapid's display on printed
  p.312 has `(−1)^{dim 𝔞_R^G}`. Since `dim 𝔞_R^G = dim 𝔞_R^Q + dim 𝔞_Q^G`, each of the two
  truncations differs from Lapid's by the same real sign `(−1)^{dim 𝔞_Q^G}`. This sign cancels in
  `Λ^{T,Q}φ(x) · conj(Λ^{T,Q}ψ(x))`, so the integrand is Lapid's.
- `twistedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω` is the sum over `SQ ⊆ SP` of the
  Bochner integrals over `Q(F) \ G(𝔸)¹` (for `parabolicNormOneQuotientMeasure … SQ μ₁`) of the
  integrand evaluated at a representative `q.out` of each coset. An integral of a non-integrable
  function is `0`.
- `IsTwistedTruncatedInnerProductConvergent hG hi D hK hρ μ₁ SP Tp φ ψ ω`: every one of these
  integrands is integrable.
- `HasRegularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω₀ v`: there are a function
  `I` on `𝔞_{0,ℂ}^* = (V T →ₗ[ℝ] ℂ)` and sets `U`, `W` with
  - `IsMeromorphicInCoordinatesOn I U`: in every complex linear coordinate system, `I` is
    meromorphic with domain of holomorphy `U` (open and dense);
  - `ω₀ ∈ U` and `I ω₀ = v`;
  - `W` nonempty and open in every complex linear coordinate system;
  - on `W` the integrals converge (`IsTwistedTruncatedInnerProductConvergent`) and
    `I = twistedTruncatedInnerProduct`.
- `regularizedTruncatedInnerProduct hG hi D hK hρ μ₁ SP Tp φ ψ ω₀`: a chosen `v` with
  `HasRegularizedTruncatedInnerProduct … ω₀ v` if one exists, and `0` otherwise.

## Correspondence with the source

- *The cone.* Lapid allows any simplicial cone `C` of `𝔞_P^G`; the module fixes
  `χ_C = τ̂_P`, the characteristic function of `{X : ϖ(X) > 0 for ϖ ∈ Δ̂_P}`, which is the cone
  in his Lemma 5 (1). On `𝔞_P^G` this is the open simplicial cone spanned by the coroots
  `α^∨`, `α ∈ Δ_P` (the basis dual to `Δ̂_P`), so it is one of Lapid's cones, with
  `d = dim 𝔞_P^G` generators. The `Q`-term of `twistedTruncatedInnerProduct` is then Lapid's
  `Q`-term of `I_P(φ, ψ, χ_C, T, ω)`: the product of the two relative truncations is Lapid's
  `Λ^{T,Q}φ \overline{Λ^{T,Q}ψ}` (the individual truncations each differ from Lapid's display by
  the real sign `(−1)^{dim 𝔞_Q^G}`, which cancels, as explained under
  `twistedPairingIntegrand`), the twist is the same `e^{⟨ω, H_Q(g)⟩}`, and the characteristic
  functions are the same `τ_Q^P(H_Q(g) − T) χ_C(H_P(g) − T)`.
- *Meromorphic continuation.* For automorphic forms and sufficiently regular `T`, Lapid's
  `I_P(φ, ψ, χ_C, T, ω)` at an `ω` outside the convergence region is the value of the meromorphic
  continuation of the convergent integral, at points where that continuation is holomorphic; it
  can have singularities along hyperplanes. `HasRegularizedTruncatedInnerProduct` says that `v`
  is such a value: some meromorphic function holomorphic at `ω₀` takes the value `v` there and
  agrees with the absolutely convergent integrals on a nonempty open set. It is defined for
  arbitrary functions `φ`, `ψ` and every `T`; it simply has no witness when these requirements
  fail, and `regularizedTruncatedInnerProduct` is then `0`. The parameter space `𝔞_{0,ℂ}^*` has
  no chosen topology, so openness and meromorphy are required in every complex linear coordinate
  system, as in `IsMeromorphicInCoordinatesOn`.
- *Uniqueness.* The definition alone does not show that two such values agree, so
  `regularizedTruncatedInnerProduct` makes a choice. For `φ, ψ ∈ 𝒜_P` the value is unique:
  `|e^{⟨ω, H⟩}| = e^{⟨Re ω, H⟩}`, so the set of absolute convergence is a tube over a convex set
  of real parts (by convexity of the exponential); its interior is connected and contains every
  open `W` on which the integrals converge; the integrals are holomorphic there. A meromorphic
  function on `ℂⁿ` that agrees with them on a nonempty open subset agrees with them at every
  point of that interior where it is holomorphic, so two such functions agree at every point
  where both are holomorphic. This module does not prove it.
- *Measures.* Lapid integrates over `Q(F) \ G(𝔸)¹` for the quotient of a Haar measure (§2,
  printed p.311) by the counting measure on `Q(F)`. When `μ₁` is a Haar measure on `G(𝔸)¹`,
  `parabolicNormOneQuotientMeasure … SQ μ₁` is this quotient measure. The definition accepts any
  measure `μ₁`, and then it is only the push-forward of the restriction of `μ₁` to the chosen
  Borel fundamental domain, which need not be independent of that domain (for a Dirac mass at a
  point outside the domain it is zero, while for a translate of the domain containing the point
  it is not).
- *Representatives.* The integrand is evaluated at `q.out`. Take `ν` generic, so that the index
  sets `SQ ⊆ SP` describe standard parabolic subgroups `Q ⊆ P`, and `φ, ψ` left invariant under
  `P(F)`. Then the relative truncations `Λ^{T,Q}φ`, `Λ^{T,Q}ψ` are left `Q(F)`-invariant, and so
  are the projection `H_Q` of the height and both cutoffs `τ_Q^P(H_0 − T)` and
  `τ̂_P(H_0 − T)`, which depend on `H_0(x)` only through `H_Q(x)`. So the integrand does not
  depend on the representative.
- *The variable `T`.* `T` ranges over `𝔞_0 = V T`; only its component in `𝔞_0^G` enters, since
  `τ_Q^P`, `τ̂_P` and the characteristic functions inside the relative truncations only see
  components of their argument in `𝔞_0^G`. Lapid takes `T` sufficiently regular in the positive
  chamber; the definitions make sense for every `T`, and the statements that use them say which
  `T` they concern.

## Scope

The module defines the objects; it proves only the discreteness of `P(F)` in `G(𝔸)¹`. It
contains no statement about the convergence of the integrals, the existence or uniqueness of the
continuation, or Lapid's Lemma 5.
