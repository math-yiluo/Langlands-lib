# Non-degenerate exponents of relative Eisenstein series

Module `Langlands.Global.AdelicRelativeEisensteinExponentGeneralPositionStatement`, namespace
`Langlands.Global`. It states one proposition, `RelativeEisensteinExponentGeneralPositionStatement`,
and proves nothing. The proposition is the exponent condition in the proof of Lapid's
Proposition 5, for Eisenstein series on the Levi component `M_Q` of a standard parabolic
subgroup `Q`.

## Hypotheses

The binders and hypotheses are those of `EisensteinRegularizedPairingDefinedStatement`:

- a number field `F`; an affine group scheme `G` over `F`, locally of finite type, connected
  reductive (`hG`); a maximal split torus `i : T → G` (`hi`, with `i` a monomorphism) and a
  generic cocharacter `ν` (`hν`), which fix the standard parabolic family
  `StandardParabolicFamily.ofMaximalSplitTorus`; relative root reflection data `D`; and `hρ`,
  bijectivity of the real restriction `restrictToTorus F i ν ∅` from characters of the minimal
  standard parabolic to the split torus;
- a subgroup `K` of `G(𝔸)` that is maximal compact (`IsMaximalCompactSubgroup`), gives the
  Iwasawa decomposition for the minimal standard parabolic (`hK₀`) and for every standard
  parabolic (`hK`), and is compatible with the positive part of every Siegel torus setup
  (`AdelicSiegelFactors.IsPositiveTorusCompatible`). `Kinf` is its archimedean component;
- a matrix representation `rho : G → GL_N` that is a closed immersion (`IsClosedSubgroup rho`),
  used for growth; `hsmooth : G` smooth over `F` of relative dimension `d`; and `hcalc`, a
  commutator datum `AdelicDifferentialCommutator` for `hsmooth`;
- standard indices `SQ`, `S₁`, `S₂` with `S₁ ⊆ SQ`, `S₂ ⊆ SQ` and `S₁ ≠ SQ ∨ S₂ ≠ SQ`. Thus
  `Q_j ⊆ Q` and at least one source parabolic `Q_j` is proper in `Q`. `J`, `L₁`, `L₂` are the
  corresponding indices of the standard family;
- forms `ψ_j` with `IsSquareIntegrableInducedForm` for `Q_j` (the space `𝒜²_{Q_j}`);
- for `j = 1, 2`, a nested Levi presentation `t_j` of `Q_j` inside `Q`, a function
  `E_j : X^*(Q_j) ⊗ ℂ → (G(𝔸) → ℂ)` and a set `D_j` of complex parameters, such that
  - in every real linear chart `e : ℝⁿ ≃ X^*(Q_j) ⊗ ℝ`, the set of `x` with `i e(x) ∈ D_j` is
    open and dense;
  - for every `g`, `λ ↦ E_j(λ)(g)` satisfies `IsMeromorphicInCoordinatesOn` with domain
    `D_j`: in every complex linear chart it is meromorphic on the whole parameter space, and
    `D_j` is an open dense set on which it is holomorphic;
  - there is `R` such that, at every parameter whose intrinsic image is `R`-regular in the
    chamber of `M_Q`, the relative series of the parameter twist of `ψ_j` is absolutely
    summable and `E_j(λ)` is that series `E^Q_{Q_j}(ψ_j, λ)`;
  - at every imaginary parameter in `D_j`, `E_j` is automorphic on `Q`
    (`StandardParabolicFamily.IsAutomorphicOn` with `hsmooth`, `Kinf`, `rho`);
- real linear coordinates `e_j : ℝ^{n_j} ≃ X^*(Q_j) ⊗ ℝ`. A pair `y = (y₁, y₂)` stands for
  `μ_j = i e_j(y_j)`. `Y` is the set of pairs whose restrictions to the split torus differ by
  an element of the relative root span, that is, pairs with equal `𝔞_G`-components.

## Conclusion

There is a set `Z` of pairs with `Y ∩ Z` closed and `Y ⊆ closure (Y ∖ Z)`. For every `y ∈ Y ∖ Z`
there are finite families of functions `f_{R,j}`, `f'_{R,j}` and parameters `λ_{R,j}`,
`λ'_{R,j}`, indexed by the standard indices `R` of the family, and a common degree `n`, such that
for every `R ≤ J`:

- each `f_{R,j}` has a polynomial orbit of degree at most `n` with label `λ_{R,j}`
  (`StandardParabolicFamily.HasPolynomialOrbit`), and likewise for `f'_{R,j}` and `λ'_{R,j}`;
- the constant terms along `R` decompose:
  `E_1(μ_1)_R = ∑_j f_{R,j}` and `E_2(μ_2)_R = ∑_j f'_{R,j}`;
- for all `j`, `j'`, every simple root `α ∈ Δ₀^Q ∖ Δ₀^R`, and every `H` with `β(H) = 0` for
  `β ∈ Δ₀^R`, zero level projection to `𝔞_Q`, and `β(H) = δ_{αβ}` for `β ∈ Δ₀^Q ∖ Δ₀^R` (so
  `H` is the coweight `ϖ_α^∨` of `α` in `𝔞_R^Q`):
  `relativeTruncatedInnerProductExponent … R (λ_{R,j}) (λ'_{R,j'}) H ≠ 0`.

The linear form `relativeTruncatedInnerProductExponent` evaluates
`λ + conj λ' − 2ρ_R` at `H`, after removing the `𝔞_Q` projection. The labels of
`HasPolynomialOrbit` are unnormalized, so the two half-modulus contributions are subtracted
before the paired exponent is tested.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, Clay Math.
Proc. 13 (2011), pp. 309–331, `lapid-2011-asymptotic-inner-product-truncated-eisenstein`.
By §5.2 (printed p. 320), the singularities of `I(φ, ψ, T, ω)` in `ω` lie on the hyperplanes
`⟨ω + λ + μ̄, ϖ^∨⟩ = 0`. Here `λ` and `μ` are exponents of the two constant terms, and the second
enters through its complex conjugate. Proposition 4 and formulas (12)–(13) (printed pp. 321–322)
identify the constant-term exponents of Eisenstein series. Lemma 6 (p. 322) controls the real
parts of the Weyl-translated exponents of the inducing forms. The proof of Proposition 5
(p. 323) uses these to show that, for parameters in general position, no pole equation holds at
`ω = 0`. That is, the paired exponent is nonzero on every chamber coweight.

Provenance: derived. The proposition isolates this condition for the Levi component `M_Q`. It
uses relative Eisenstein series from `Q_1, Q_2 ⊆ Q` to `Q`, imaginary parameters, unnormalized
orbit labels and a general-position set `Z` that is closed with empty interior in `Y`. The finite
decompositions and the exceptional set are part of the proposition.
