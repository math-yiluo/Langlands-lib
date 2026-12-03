# Common convergence of the twisted integrals of truncated automorphic forms

Module `Langlands.Global.AdelicRegularizedTruncatedInnerProductConvergenceStatement`, namespace
`Langlands.Global`. It states one proposition,
`TwistedTruncatedInnerProductCommonConvergenceStatement`, and proves nothing. Imports:

- `Langlands.Global.AdelicRegularizedTruncatedInnerProduct`, for the absolute convergence
  `IsTwistedTruncatedInnerProductConvergent` of the integrals defining the `ω`-twisted integral
  `twistedTruncatedInnerProduct` (namespace `Langlands.Global.ArthurTruncation`);
- `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement`, for the four
  conditions on the maximal compact subgroup used there;
- `Langlands.Global.AdelicStandardParabolicFamilyConstruction`, for the standard parabolic family
  `StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν` and its automorphic forms
  `IsAutomorphicOn`;
- `Langlands.Global.AdelicHarishChandraDecomposition`, for `StandardParabolicFamily.finsetIndex`.

The proposition is an intermediate step of the proof of
`RegularizedTruncatedInnerProductBasicStatement`: the module
`Langlands.Global.AdelicTwistedPairingConvergence` proves it from the rapid decay of relatively
truncated forms (`ArthurTruncation.twistedTruncatedInnerProductCommonConvergence_of_rapidDecay`),
and the module `Langlands.Global.AdelicRegularizedTruncatedInnerProductBasicReduction` derives
`RegularizedTruncatedInnerProductBasicStatement` from it
(`regularizedTruncatedInnerProductBasic_of_commonConvergence`).

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`). §5.2, printed p.320: the integral `I^G(φ, ψ, T, ω)` converges when
  `Re(ω + E_P(φ) + E_P(ψ)) ⊆ 𝔞_{P,−}^*` for all `P`. Here `E_P(φ)` is the multiset of
  exponents of the constant term `φ_P` in the expansion (1) on printed p. 311.
- H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12
  (1999), 173–240, cited by Lapid for §5.2. Not consulted here.

Provenance: derived. Lapid's convergence condition describes, for one pair `φ`, `ψ`, a set of
parameters `ω` defined by finitely many strict inequalities on `Re ω`, which contains a translate
of a fixed open cone; for finitely many pairs these translates meet in a nonempty open set. The
proposition states this consequence for finite families of forms, which is the form in which it is
used to compare the meromorphic continuations attached to different pairs. From printed p.318 on,
Lapid takes `T` sufficiently regular in the positive Weyl chamber; the proposition is stated for
`T` beyond a threshold `c₀` chosen after the group data, the range in which the rapid decay of
relatively truncated forms on Siegel sets is stated in the Library
(`RelativeTruncationRapidDecayStatement`, based on Arthur 2005, Proposition 13.2(a), printed
p. 71). This rapid decay supplies the estimate used to prove convergence.

## The statement

The proposition quantifies over: a number field `F`; a connected reductive `G` (`hG`); a maximal
split torus `i` (`hi`) with generic cocharacter `ν` (`hν`); reflection data `D`; the bijectivity
`hρ` of the restriction of real character parameters of the minimal parabolic to the torus; a subgroup
`K` of `G(𝔸)` with the four conditions of `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`
(maximal compact, Iwasawa for the minimal standard parabolic, `hK₀`, Iwasawa for every standard
parabolic, compatible with every positive torus setup); a closed matrix embedding
`rho : G → GL_N`; a smooth structure `hsmooth` of relative dimension `d`; and a Haar measure
`μ₁` on `G(𝔸)¹`. Write `K_∞ = K ∩ G(F_∞)` and `𝓕 = ofMaximalSplitTorus hG i hi ν hν`. A
threshold `c₀ ∈ ℝ` is chosen after these data and before the remaining data, and the truncation
parameter `T ∈ V T` is required to satisfy `c₀ < α(T)` for every simple relative root `α`
(`simpleRelativeRoots i ν`). A set `W` of `ω ∈ 𝔞_{0,ℂ}^* = (V T →ₗ[ℝ] ℂ)` is called open if its
preimage under every complex linear isomorphism `ℂ^n ≃ 𝔞_{0,ℂ}^*` is open.

After the threshold the proposition quantifies over a finite set `SP ⊆ Δ_0`
(`simpleFinset ν hG hi`; the standard parabolic `P` with `Δ_0^P = SP`), `T ∈ V T` beyond the
threshold, natural numbers `m`, `m'` and families `φs : Fin m → (G(𝔸) → ℂ)`,
`ψs : Fin m' → (G(𝔸) → ℂ)` with `𝓕.IsAutomorphicOn hsmooth K_∞ rho (𝓕.finsetIndex SP)` for every
`φs a` and every `ψs b` (automorphic forms on `P(F) U_P(𝔸) \ G(𝔸)`). The conclusion: there is a
nonempty open set `W` of parameters such that for every `ω ∈ W` and all `a`, `b`,
`IsTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ μ₁ SP T (φs a) (ψs b) ω`, that is, for
every `Q ⊆ P` the integrand of the `Q`-term of `I_P(φs a, ψs b, τ̂_P, T, ω)` is integrable on
`Q(F) \ G(𝔸)¹` for the quotient measure of `μ₁`.

## Use

Each regularized value is the value of a meromorphic continuation from some open set on which the
integrals converge (`HasRegularizedTruncatedInnerProduct`). For finitely many pairs `φ_a`, `ψ_b`,
a common open convergence set `W` lets one compare these continuations with that of the pair
`∑_a c_a φ_a`, `∑_b d_b ψ_b`: on `W` the integral of the combination is `∑_{a,b} c_a conj(d_b)`
times the integrals of the pairs. This is the content of clause 4 (sesquilinearity, for `T`
beyond the threshold) of `RegularizedTruncatedInnerProductBasicStatement`
(`Langlands.Global.AdelicRegularizedTruncatedInnerProductBasicStatement`).
