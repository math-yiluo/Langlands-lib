# Common convergence of the twisted Levi integrals of truncated automorphic forms

Module `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductConvergenceStatement`,
namespace `Langlands.Global`. It states one proposition,
`LeviTwistedTruncatedInnerProductCommonConvergenceStatement`, and proves nothing. Imports:

- `Langlands.Global.AdelicLeviRegularizedTruncatedInnerProduct`, for the absolute convergence
  `IsLeviTwistedTruncatedInnerProductConvergent` of the integrals defining the `ω`-twisted Levi
  integral `leviTwistedTruncatedInnerProduct` (namespace `Langlands.Global.ArthurTruncation`);
- `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement`, for the four
  conditions on the maximal compact subgroup used there;
- `Langlands.Global.AdelicStandardParabolicFamilyConstruction`, for the standard parabolic family
  `StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν` and its automorphic forms
  `IsAutomorphicOn`;
- `Langlands.Global.AdelicHarishChandraDecomposition`, for `StandardParabolicFamily.finsetIndex`.

The analogous proposition for the integrals `I_P` on `G(𝔸)¹` is
`TwistedTruncatedInnerProductCommonConvergenceStatement` in the module
`Langlands.Global.AdelicRegularizedTruncatedInnerProductConvergenceStatement`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`). In §5.2, printed p.320, the integral `I^G(φ, ψ, T, ω)` on the norm-one group converges when
  `Re(ω + E_P(φ) + E_P(ψ)) ⊆ 𝔞_{P,−}^*` for all `P`, with `E_P(φ)` the exponents of the
  constant term `φ_P`. In §7, printed p.324, Lapid uses this construction on the norm-one Levi
  and averages the right translates over `K`.
- H. Jacquet, E. Lapid and J. Rogawski, *Periods of automorphic forms*, J. Amer. Math. Soc. 12
  (1999), §12, printed pp.207–208, defines a regularized pairing and uses a `K`-averaged Levi
  pairing in equation (48). Lapid credits this work in §5.2.

Lapid's convergence criterion gives a region containing a translate of a fixed open cone for
each pair on the norm-one Levi. Finitely many such translates have a nonempty open intersection.
The formal proposition gives a common convergence region for the weighted, `K`-averaged
integral on the full adelic Levi. The estimate in `AdelicLeviTwistedPairingConvergence` obtains
this region using uniform rapid decay in Levi Siegel charts and compact support in the split
direction. The shared region is used to compare the meromorphic continuations attached to
different pairs. Lapid takes `T` sufficiently regular in the positive Weyl chamber starting on
printed p.318. The formal threshold `c₀` is the one for relative truncation rapid decay
(`RelativeTruncationRapidDecayStatement`, Arthur 2005, Proposition 13.2(a), printed p.71).

## The statement

The proposition quantifies over: a number field `F`; a connected reductive `G` (`hG`); a maximal
split torus `i` (`hi`) with generic cocharacter `ν` (`hν`); reflection data `D`; the bijectivity
`hρ` of the restriction of characters of the minimal standard parabolic to the torus; a subgroup
`K` of `G(𝔸)` with the four conditions of `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`
(maximal compact, Iwasawa for the minimal standard parabolic, `hK₀`, Iwasawa for every standard
parabolic, compatible with every positive torus setup); a closed matrix embedding
`rho : G → GL_N`; and a smooth structure `hsmooth` of relative dimension `d`. Write
`K_∞ = K ∩ G(F_∞)` and `𝓕 = ofMaximalSplitTorus hG i hi ν hν`. A threshold `c₀ ∈ ℝ` is chosen
after these data and before the remaining data, and the truncation parameter `T ∈ V T` is
required to satisfy `c₀ < α(T)` for every simple relative root `α` (`simpleRelativeRoots i ν`).
A set `W` of `ω ∈ 𝔞_{0,ℂ}^* = (V T →ₗ[ℝ] ℂ)` is called open if its preimage under every complex
linear isomorphism `ℂ^k ≃ 𝔞_{0,ℂ}^*` is open.

After the threshold the proposition quantifies over a standard index `S` (the standard parabolic
`Q` with `Δ_0^Q = S.roots`), a Haar measure `μ_M` on `M_Q(𝔸)`, `n`, a linear isomorphism
`e : ℝⁿ ≃ X^*(Q) ⊗ ℝ` and a continuous compactly supported `β : ℝⁿ → ℝ`, parameters
`x, x' ∈ X^*(Q) ⊗ ℂ`, `T ∈ V T` beyond the threshold, natural numbers `m`, `m'` and families
`φs : Fin m → (G(𝔸) → ℂ)`, `ψs : Fin m' → (G(𝔸) → ℂ)` with
`𝓕.IsAutomorphicOn hsmooth K_∞ rho (𝓕.finsetIndex S.1)` for every `φs a` and every `ψs b`
(automorphic forms on `Q(F) U_Q(𝔸) \ G(𝔸)`). The conclusion: there is a nonempty open set `W` of
parameters such that for every `ω ∈ W` and all `a`, `b`,
`IsLeviTwistedTruncatedInnerProductConvergent hG hi D hK₀ hρ S.1 μM T e β x x' (φs a) (ψs b) ω`,
that is, for every `R ⊆ Q` the integrand of the `R`-term of the Levi integral is integrable on
`K × (R ∩ M_Q)(F) \ M_Q(𝔸)` for the product of the normalized Haar measure of `K` and the
quotient measure of `μ_M`.

## Use

Each regularized value is the value of a meromorphic continuation from some open set on which the
integrals converge (`HasRegularizedLeviTruncatedInnerProduct`). For finitely many pairs `φ_a`,
`ψ_b`, a common open convergence set `W` lets one compare these continuations with that of the
pair `∑_a c_a φ_a`, `∑_b d_b ψ_b`: on `W` the integral of the combination is
`∑_{a,b} c_a conj(d_b)` times the integrals of the pairs. This is the content of clause 4
(sesquilinearity, for `T` beyond the threshold) of
`LeviRegularizedTruncatedInnerProductBasicStatement`
(`Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductBasicStatement`).
