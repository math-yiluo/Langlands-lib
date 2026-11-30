# Strict signs for proper constant terms from inducing-form Siegel decay

Module `Langlands.Global.AdelicInducingConstantTermStrictSigns`, namespace
`Langlands.Global.StandardParabolicFamily`. The module states
`InducingConstantTermStrictSignsStatement` and proves it as
`inducingConstantTermStrictSigns`. The proof uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## The statement

Fix a standard parabolic family `fam` of `G` over the number field `F`,
with maximal split torus `T`, simple relative roots `Δ` and, for a
standard index `J`, the parabolic `P_J = M_J U_J`, the split component
`A_J` of `M_J` and its positive real points `𝔄_J`. The notation is that
of `AdelicRelativeExponentCoefficients`.

`fam.InducingConstantTermStrictSignsStatement` says the following. Let
the data and hypotheses be:

- a commutative group scheme `T₀` with `j : T₀ → T` such that
  `IsSiegelAlgebraicSetup F G T i ν T₀ j` holds; write `a_G` for
  `positiveMap`, from the positive real points of `T₀(𝔸)` to `G(𝔸)`, and
  `δ(a)` for the Siegel modulus `siegelModulus` of the minimal standard
  parabolic at `a`;
- a matrix representation `rho : G → GL_N` with `0 < N` and
  `IsClosedSubgroup rho`; write `σ(a) = 1 + log ‖a_G(a)‖`, with
  `‖·‖ = adelicHeight` the adelic height defined by `rho`;
- standard indices `Q ≤ I`, with a `Fintype` instance on
  `OmittedLeviSimpleRoot I Q`;
- `hsmooth : SmoothOfRelativeDimension d G.X.hom` and a subgroup `Kinf` of
  `G(𝔸_∞)`;
- a function `φ : G(𝔸) → ℂ` which is automorphic on
  `U_I(𝔸) M_I(F) ∖ G(𝔸)` for `hsmooth`, `Kinf` and `rho`
  (`fam.IsAutomorphicOn hsmooth Kinf rho I φ`);
- split-component equivariance (`IsSplitComponentEquivariant`):
  `φ(a g) = δ_{P_I}(a)^{1/2} φ(g)` for `a` in the split component of
  `M_I(𝔸)` and every `g`;
- rapid logarithmic decay along the inducing Levi
  (`fam.HasSiegelLogDecayAlongLevi j rho I φ`): for every positive
  threshold `t`, compact `Ω ⊂ G(𝔸)`, `B ≥ 0` and `p ∈ ℕ` there is
  `C ≥ 0` with `‖φ(a_G(a) x)‖ σ(a)^p ≤ C δ(a)^{1/2}` for all `x ∈ Ω` and
  all `a` in the weak simple-root chamber of threshold `t` with
  `log |β(j(a))| ≤ B` for every simple root `β ∉ I`;
- a finite set `s` of complex character parameters of `P_Q` and a family
  `c` of functions forming an automorphic exponent decomposition of the
  constant term of `φ` along `P_Q`
  (`fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho Q
  (fam.constantTerm Q φ) s c`): the constant term is `∑_{μ ∈ s} c μ`,
  and each `c μ` is automorphic on `U_Q(𝔸) M_Q(F) ∖ G(𝔸)` with normalized
  exponent `μ` (`HasExponent`);
- a parameter `μ ∈ s` with `c μ ≠ 0`.

Then `fam.HasNegativeRelativeExponentCoefficients I Q μ` holds: after
restriction to `A_Q`, the real part of `μ` is a combination of the simple
roots in `I ∖ Q` with strictly negative real coefficients.

## Proof

The theorem `inducingConstantTermStrictSigns` applies the private theorem
`hasNegativeRelativeExponentCoefficients_of_siegelDecay`, whose proof
verifies the hypotheses of `relativeExponentCoefficientsOfRays` with the
fundamental rays of the Siegel setup.

1. *Unit norm on `𝔄_I`.* Automorphy makes `φ` continuous and invariant
   on the left under `U_I(𝔸)`, so the constant-term integrand along `P_Q`
   is integrable (`integrable_constantTermIntegrand_of_le`).
   Split-component equivariance says that `φ` has normalized exponent
   `0` along `P_I`, with a constant polynomial (private lemma
   `hasExponent_zero_of_splitEquivariant`). For `a ∈ 𝔄_I` and `b ∈ 𝔄_Q`
   with the same image in `G(𝔸)`, `exponent_value_eq_of_constantTerm`
   gives `b^{μ + ρ_Q} = a^{ρ_I}` for the nonzero component `c μ`. The
   half moduli agree at such points
   (`standardNestedHalfModulusCompatibility`), so `b^{ρ_Q} = a^{ρ_I} ≠ 0`
   and `b^μ = 1`.
2. *Rays.* `exists_siegelFundamentalRays` gives points `r α` of the
   positive Siegel torus, one per simple root, with `log |β(j(r α))| = 0`
   for `β ≠ α` and `log |α(j(r α))| > 0`. All powers of `r α` lie in the
   weak simple-root chamber of threshold `1`. For `α ∉ Q` there is
   `b_α ∈ 𝔄_Q` with image `a_G(r α)` in `G(𝔸)`.
3. *Growth of the height.* For a simple root `α`, the root logarithm of
   `(r α)^n` is `n log |α(j(r α))|`, and the absolute logarithm of a
   character is at most an affine function of the logarithmic height
   (`exists_abs_characterLog_le`, which uses `0 < N` and the closedness
   of `rho`). Hence `σ((r α)^n) → ∞` (private lemma
   `tendsto_siegelHeight_pow`).
4. *Normalized vanishing of the constant term.* Let `α ∈ I ∖ Q` and
   `g ∈ G(𝔸)`. Every simple root `β ∉ I` differs from `α`, so its
   logarithm vanishes on all powers of `r α`. The averaging lemma
   `exists_compact_siegelRightFactors_constantTerm` for the compact set
   `{g}` gives a compact set `Ω'` of right factors. A bound on `φ` over
   `a_G(a) Ω'` that depends only on the chamber point `a` passes to the
   constant term along `P_Q` at `a_G(a) g`. The averaging lemma requires
   left invariance of `φ` under the rational points of `U_Q`; these lie in
   `P_I(F)`, under which `φ` is invariant by automorphy. The decay
   hypothesis with `t = 1`, `Ω'`, `B = 0` and `p = 1` gives the majorant
   `C δ(a)^{1/2} / σ(a)` at the chamber points with nonpositive
   logarithms outside `I`. At the other chamber points a bound from
   continuity on `Ω'` serves. Therefore the absolute value of
   `C_Q φ(a_G((r α)^n) g) / δ((r α)^n)^{1/2}` is at most `C / σ((r α)^n)`,
   which tends to `0` (private lemma
   `tendsto_normalizedConstantTerm_on_leviRay`).
5. *Strict norm on the rays.* The image of `b_α^n` is `a_G((r α)^n)`, and
   `δ_{P_Q}(b_α^n)^{1/2} = δ((r α)^n)^{1/2}`
   (`halfModulus_eq_siegelSqrt_of_positiveSplitComponent` with
   `standardNestedHalfModulusCompatibility`). Step 4 is thus the
   half-modulus-normalized vanishing of the constant term along the ray of
   `b_α`, from every starting point `g`. `normalizedExponentRayVanishing`
   applied to the decomposition gives `|b_α^μ| < 1` for the nonzero
   component `c μ`.
6. `relativeExponentCoefficientsOfRays`, with steps 1, 2 and 5, gives the
   strict relative coefficients.

## Relation to the sources

The decay hypothesis is the form of the Mœglin–Waldspurger estimate for
square-integrable forms (I.4.11) that the Library proves for
square-integrable inducing forms as
`squareIntegrableInducedFormAmbientDecay`. The conclusion is the sign
condition used in the proof of Lemma 6 of Lapid, where the real part of an
exponent `μ ∈ E_{P_w}(φ)` of `φ ∈ A²_P` has strictly negative coefficients
on the simple roots `Δ^P_{P_w}`. Mœglin and Waldspurger prove the
necessity part of I.4.11 (pp. 76–77) from the square integrability of
`a ↦ a^{-ρ_{P′}} φ_{P′}(a g)` on a ray in the split component of a maximal
parabolic `P′`. This module uses instead the pointwise vanishing of the
half-modulus-normalized constant term along one fundamental ray for each
omitted simple root, obtained from the decay hypothesis, together with the
finite exponent decomposition of the constant term.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein
  Series*, Cambridge University Press, 1995, I.4.11, pp. 74–77.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, in: *On Certain L-Functions*, Clay Math. Proc. 13,
  Amer. Math. Soc., 2011, pp. 309–331: §6, (13) and Lemma 6 with the
  start of its proof, p. 322.
