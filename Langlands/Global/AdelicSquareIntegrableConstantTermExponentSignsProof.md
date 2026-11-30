# Strict signs for exponents of square-integrable inducing forms

Module `Langlands.Global.AdelicSquareIntegrableConstantTermExponentSignsProof`.
The theorem `Langlands.Global.squareIntegrableConstantTermExponentSigns`
proves `SquareIntegrableConstantTermExponentSignsStatement` of the module
`Langlands.Global.AdelicSquareIntegrableConstantTermExponentSigns`. It uses
only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## What is proved

The statement quantifies over a number field `F`, an affine group scheme
`G` of finite type over `F`, a standard parabolic family `fam` of `G`
(which contains the hypothesis that `G` is connected reductive), and a
subgroup `K` of `G(𝔸)`. Its hypotheses are:

- `K` is a maximal compact subgroup of `G(𝔸)`;
- for every standard index `J`, the preimage of `K` in `M_J(𝔸)` is a
  maximal compact subgroup of `M_J(𝔸)`;
- `P₀(𝔸) K = G(𝔸)` for the minimal standard parabolic `P₀`
  (`IsIwasawaCompact`);
- a matrix representation `rho : G → GL_N` with `IsClosedSubgroup rho`,
  and `hsmooth : SmoothOfRelativeDimension d G.X.hom`;
- a standard index `I` and a square-integrable inducing form `φ` along
  `P_I` (`IsSquareIntegrableInducedForm`): `φ` is automorphic on
  `U_I(𝔸) M_I(F) ∖ G(𝔸)` for the archimedean part of `K` and `rho`, it
  satisfies `φ(a g) = δ_{P_I}(a)^{1/2} φ(g)` for `a` in the split component
  of `M_I(𝔸)`, and `(k, m) ↦ δ_{P_I}(m)^{-1} |φ(m k)|²` is integrable on
  `K × A_{M_I} M_I(F) ∖ M_I(𝔸)`;
- a standard index `I₁ < I`, with a `Fintype` instance on the simple roots
  in `I` and not in `I₁`;
- a finite automorphic exponent decomposition `(s, c)` of the constant
  term of `φ` along `P_{I₁}`, for the archimedean part of `K` and `rho`;
- a parameter `μ ∈ s` with `c μ ≠ 0`.

The conclusion is `fam.HasNegativeRelativeExponentCoefficients I I₁ μ`:
after restriction to the split component of `P_{I₁}`, the real part of
`μ` is a combination of the simple roots in `I ∖ I₁` with strictly
negative coefficients. The hypothesis on the maximal compact subgroups of
the Levi factors is not used by the proof.

## Proof

Choose an algebraic Siegel setup `(T₀, j)` for the family
(`exists_isSiegelAlgebraicSetup`, which uses that `G` is connected
reductive, that `T` is a maximal split torus and that the cocharacter of
the family is generic). Then distinguish the size `N` of the matrices.

- *`N = 0`.* A closed subgroup of `GL_0` has trivial adelic points
  (`subsingleton_adelicGroupPoints_of_rank_zero`). Since `I₁ < I`, some
  simple root `α` lies in `I` and not in `I₁`. The fundamental ray `r α`
  of `exists_siegelFundamentalRays` satisfies `log |α(j(r α))| > 0`. The
  map `T(𝔸) → G(𝔸)` is injective because `T → G` is a closed embedding
  (`isClosedEmbedding_map_of_isClosedSubgroup`), so the torus point
  `j(r α)` is trivial and its root logarithm is `0`, a contradiction. The
  conclusion therefore holds vacuously.
- *`0 < N`.* The theorem `squareIntegrableInducedFormAmbientDecay` gives
  rapid logarithmic decay of `φ`, relative to the square root of the Siegel
  modulus, on the ambient chamber where the logarithms of the simple roots
  outside `I` are bounded above (`HasSiegelLogDecayAlongLevi`). Its
  hypotheses are that `G` is connected reductive, the maximality of `K`,
  `P₀(𝔸) K = G(𝔸)`, the closedness of `rho`, `0 < N`, the square
  integrability of `φ` and the Siegel setup.
  `inducingConstantTermStrictSigns` (module
  `AdelicInducingConstantTermStrictSigns`) then applies with `Kinf` the
  preimage of `K` in `G(𝔸_∞)`, the automorphy and equivariance clauses of
  square integrability, this decay and the given decomposition. It yields
  the strict relative coefficients for every nonzero component.

Within `inducingConstantTermStrictSigns`, split-component equivariance
and the nested half-modulus identity give character norm one, on the split
component of `P_I`, for every nonzero exponent of the constant term along
`P_{I₁}`. Decay along the fundamental ray of each simple root in
`I ∖ I₁` gives a character norm strictly below one there. The module
`AdelicRelativeExponentCoefficients` converts these norms into the root
coordinates.

## Relation to the sources

The statement is the sign condition used before Weyl transport in the
proof of Lemma 6 of Lapid. For `φ ∈ A²_P` and `μ ∈ E_{P_w}(φ)` it is
written there, citing Mœglin–Waldspurger I.4.11, that
`μ = ∑_{α ∈ Δ^P_{P_w}} c_α α` with `Re c_α < 0` (p. 322). Lapid feeds it
into the exponent inclusion (13) for the constant terms of Eisenstein
series. The decay input is the Library's form of the estimate of
Mœglin–Waldspurger I.4.11 for square-integrable inducing forms,
`squareIntegrableInducedFormAmbientDecay`. The implemented proof derives
the signs from this decay along fundamental rays rather than from the
cuspidal-support criterion of I.4.11 itself.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, in: *On Certain L-Functions*, Clay Math. Proc. 13,
  Amer. Math. Soc., 2011, pp. 309–331: §6, (13) and Lemma 6 with the
  start of its proof, p. 322.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein
  Series*, Cambridge University Press, 1995, I.4.11, pp. 74–77.
