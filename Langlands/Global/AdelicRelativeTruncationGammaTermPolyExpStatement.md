# The terms of Arthur's `Γ'` expansion of a truncated Levi pairing are polynomial exponential

Module `Langlands.Global.AdelicRelativeTruncationGammaTermPolyExpStatement`, namespace
`Langlands.Global`. It defines one real-linear form, `relativeGammaTermExponent`, and states one
proposition, `RelativeTruncationGammaTermPolyExpStatement`; it proves nothing. Its imports:

- `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement`, for the setting
  (number field, group, Iwasawa compact subgroups, the positive torus compatibility, matrix
  embeddings) and, through its imports, the relative truncation `relativeTruncation`, the height
  `height`, the coset spaces `RelativeCosets` and `parabolicRationalSubgroup`;
- `Langlands.Global.AdelicStandardParabolicFamilyConstruction`, for the canonical family
  `StandardParabolicFamily.ofMaximalSplitTorus`;
- `Langlands.Global.AdelicExponentPolynomials`, for `HasPolynomialOrbit`;
- `Langlands.Global.AdelicHarishChandraDecomposition`, for `IsAutomorphicOn`;
- `Langlands.Global.AdelicGroupNormOneFunctorial`, for the Levi embedding `AdelicGroupPoints.map`;
- `Langlands.Analysis.PolynomialExponentialLimitStatement`, for `IsPolyExpWithin`;
- `Langlands.GroupScheme.Rational.ArthurRelativeGammaPrime`, for Arthur's function
  `ArthurRelative.gammaPrime`.

## Sources

- J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) 114 (1981), 1–74,
  registered as `arthur-1981-trace-formula-invariant-form` (PDF page = printed page), §2:
  - p.13: the functions `Γ'_Q(H, X)`, the inversion formula expressing `τ̂_P(H − X)` through
    them, and the explicit formula (2.1);
  - p.14, Lemma 2.1: for `X` in a compact set, `H ↦ Γ'_P(H, X)` is supported in a fixed compact
    subset of `𝔞_P/𝔞_G`;
  - pp.15–16, Lemma 2.2: the Fourier transform of `H ↦ Γ'_P(H, X)`, an alternating sum over
    `Q ⊇ P` of `e^{λ(X_Q)}` times rational functions of `λ`; p.16: the integral of `Γ'_P(·, X)`
    is a polynomial in `X`;
  - pp.16–17: the substitution of the inversion formula into the truncated kernel, the
    unfolding of the sum over `P(F) \ G(F)` into sums over `P(F) \ Q(F)` and integrals over
    `Q(F) \ G(𝔸)¹`, and the decomposition of the latter integral into integrals over
    `N_Q(F) \ N_Q(𝔸)`, `M_Q(F) \ M_Q(𝔸)¹`, `A_Q(ℝ)^0 ∩ G(𝔸)¹` and `K`, giving that `J^T` is
    a polynomial in `T` (formula (2.3), p.17; Proposition 2.3, p.18).
- J. Arthur, *A trace formula for reductive groups II: applications of a truncation operator*,
  Compositio Math. 40 (1980), 87–121, registered as
  `arthur-1980-trace-formula-reductive-groups-II` (PDF page = printed page − 85): Lemma 1.4,
  pp.95–96, the rapid decay of truncated functions on Siegel sets.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`):
  - formula (11), printed p.321, in the proof of Lemma 5: the inner product of two truncated
    automorphic forms `Λ^T φ`, `Λ^T ψ` is polynomial exponential in `T`, with a reference to
    Lapid–Rogawski, Proposition 8.4.1; here `T` is a sufficiently regular element of the positive
    Weyl chamber (the convention fixed on printed p.318, immediately before Proposition 3), and the
    proof of Lemma 5 uses that `Λ^T` is a projection;
  - §2, printed p.312, the relative truncation `Λ^{T,P}` and `Λ^{T,P} φ = Λ^{T,P} φ_P`; Lapid
    prints the sign `(−1)^{dim 𝔞_Q^G}` on the summand of `Q`, which at level `P` is
    `(−1)^{dim 𝔞_P^G}` times Arthur's sign (see below);
  - §4, printed pp.315–316, the classes `PE^V(A)` and `PE^V_{≤ l}(A)`.
- J. Arthur, *An introduction to the trace formula* (2005), in *Harmonic Analysis, the Trace
  Formula, and Shimura Varieties*, Clay Math. Proc. 4, registered as
  `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura` (printed page `n` is PDF page
  `n + 12`): §13, p.73, the partial truncation `Λ^{T,P_1}` with the sign
  `(−1)^{dim(A_Q/A_{P_1})}` on the summand of `Q`. The Library's `relativeTruncation` has this
  sign.

Provenance: derived. Arthur carries out the computation for the kernel of the trace formula,
for `G`, and with polynomial rather than polynomial exponential dependence on `T`. The statement
isolates one term of the same computation, for the Levi subgroup `M_Q` of a standard parabolic
subgroup `Q`, written on `G(𝔸)` with the relative truncation, and for the pairing of a truncated
automorphic form with an untruncated one, as needed for Lapid's formula (11). The exponent
form, the threshold and the budget `l` for the exponents counted with multiplicity are formulated
here.

## Definition

`relativeGammaTermExponent F i ν hG hi hν D J J' S x y : V T →ₗ[ℝ] ℂ`, for sets `J`, `J'` of
characters (in use `J' ⊆ J`, the simple roots `Δ_0^Q` and `Δ_0^{R'}` of standard parabolic
subgroups `R' ⊆ Q`), a standard index `S` with parabolic subgroup `R = 𝓕.P S` of the canonical
family `𝓕`, and complex character parameters `x`, `y` of `R`, is the form

`X ↦ ⟨x + ȳ − 2ρ_R, ((X − X_Q)_{R'})_R⟩`

on `𝔞_0 = V T`. Here `X_Q = levelProjection J X` and `(·)_{R'} = levelProjection J'` are the
projections of `𝔞_0` onto `𝔞_Q` and `𝔞_{R'}` along `𝔞_0^Q` and `𝔞_0^{R'}`
(`ArthurRelative.levelProjection`), `(·)_R = toCharacterDual F i ν S.1` is the map `𝔞_0 → 𝔞_R`,
`ȳ = parameterConj F _ y`, `ρ_R = halfModulusParameter F R`, and the pairing is
`complexParameterPairing F R`. For `R ⊆ R' ⊆ Q` the vector `(X − X_Q)_{R'} = (X^Q)_{R'}` is the
component of `X` in `𝔞_{R'}^Q`, which lies in `𝔞_R`, so `(·)_R` does not change it. For `R' = R`
the form is `X ↦ ⟨x + ȳ − 2ρ_R, (X^Q)_R⟩`, the shape of the exponents in Lapid's formula (11)
for `M_Q`; for `R' = Q` it is `0`.

## The statement

`RelativeTruncationGammaTermPolyExpStatement` quantifies over the data of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`: a number field `F`; a connected
reductive `G` (`hG`); a maximal split torus `i` (`hi`) with generic cocharacter `ν` (`hν`);
reflection data `D`; the bijectivity `hρ` of the restriction of characters of the minimal
standard parabolic to the torus; a subgroup `K` of `G(𝔸)` with the four conditions of that
statement (maximal compact, Iwasawa for the minimal standard parabolic, `hK₀`, Iwasawa for every
standard parabolic, compatible with every positive torus setup); a closed matrix embedding
`rho : G → GL_N`; and a smooth structure `hsmooth` of relative dimension `d`. Write
`𝓕 = StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`, `K_∞ = K ∩ G(F_∞)`,
`H_0 = height hi hK₀ hρ` and `Λ^{T,R} = relativeTruncation hG hi D hK₀ hρ SR T`.

The conclusion: there is a real `c₀` such that for all `b, n : ℕ` there is `l : ℕ` with the
following property. Let `SQ ⊆ simpleFinset ν hG hi` and `SR ⊆ SQ`, with standard parabolic
subgroups `R = 𝓕.finsetIndex SR ⊆ Q = 𝓕.finsetIndex SQ` and Levi subgroup `M_Q = 𝓕.M Q`; let
`μ_M` be a Haar measure on `M_Q(𝔸)¹` and `μMQ` its quotient measure on `M_Q(F) \ M_Q(𝔸)¹`
(`LeftCosetSpace.discreteQuotientMeasure`). Let `φ`, `ψ` be automorphic forms on
`Q(F) U_Q(𝔸) \ G(𝔸)` (`𝓕.IsAutomorphicOn hsmooth K_∞ rho Q`). Let `k, k' ≤ b`, and let
`λ_j`, `λ'_{j'}` be complex character parameters of `R` and `f_j`, `f'_{j'}` functions on `G(𝔸)`
(`j < k`, `j' < k'`) with

- `𝓕.constantTerm R φ = ∑_j f_j` and `𝓕.constantTerm R ψ = ∑_{j'} f'_{j'}`;
- `𝓕.HasPolynomialOrbit R λ_j n f_j` and `𝓕.HasPolynomialOrbit R λ'_{j'} n f'_{j'}`.

Let `A` be the set of the forms `relativeGammaTermExponent … SQ SR' R λ_j λ'_{j'}` over all
`SR'` with `SR ⊆ SR' ⊆ SQ` and all `j`, `j'`. Then for every `g ∈ G(𝔸)` and every `T₁ ∈ V T` with
`c₀ < α(T₁)` for every simple relative root `α` there is `P : V T → ℂ` with
`IsPolyExpWithin A l P` such that for every `X ∈ V T`:

1. the function
   `m ↦ (∑_{δ ∈ R(F) \ Q(F)} Λ^{T₁,R} φ(δ m g) · Γ'^Q_R(H_0(δ m g) − T₁, X)) · \overline{ψ(m g)}`
   is integrable on `M_Q(F) \ M_Q(𝔸)¹` for `μMQ`;
2. its integral is `P(X)`.

Here `m g` is the product in `G(𝔸)` of the image of the representative `q.out ∈ M_Q(𝔸)¹` of the
point `q` of the quotient (under the Levi embedding `𝓕.l Q ≫ 𝓕.p Q`) with `g`; the sum runs over
`RelativeCosets SR SQ` (the cosets `R(F) \ Q(F)`), evaluated at the representatives
`Quotient.out c ∈ Q(F)`, as an unconditional sum `∑'`; and `Γ'^Q_R = ArthurRelative.gammaPrime
hG hi ν D SR SQ`, an integer cast to `ℂ`.

The threshold `c₀` depends only on the data before it. The budget `l` depends only on that data
and on `b` and `n`; it does not depend on `Q`, `R`, `μ_M`, the forms, their decompositions, `g`,
`T₁` or `X`. The polynomial exponential `P` may depend on everything except `X`.

## Correspondence with the sources

- *The sum over `R(F) \ Q(F)`.* For fixed `m` only finitely many cosets give a nonzero term,
  because `Γ'^Q_R(H_0(δ x) − T₁, X)` vanishes outside finitely many `δ`. This is the finiteness
  of the sums `∑_δ τ̂` behind Arthur's truncation, applied to the terms
  `τ_R^S(H) τ̂_S^Q(H − X)` of `Γ'`: write `δ = ξη` with `η ∈ S(F) \ Q(F)` and
  `ξ ∈ R(F) \ S(F)`. Then `τ̂_S^Q` depends only on `η`, and `τ_R^S ≤ τ̂_R^S` (the positive
  chamber lies in the cone where the fundamental weights are positive). Each term
  is independent of the representative, since `Λ^{T₁,R} φ` and `H_0(·) − T₁` composed with
  `Γ'^Q_R(·, X)` are left invariant under `R(F)`. The function of `m` is left invariant under
  `M_Q(F)`, because right translation by `Q(F)` permutes the cosets and `ψ` is left invariant
  under `Q(F)`; it is therefore a function on the quotient, and the representative `q.out` only
  fixes how it is evaluated.
- *Arthur's expansion.* Summed over `R ⊆ Q`, the functions in item 1 (before pairing with `ψ`)
  give `Λ^{T₁ + X, Q} φ` (Arthur 1981, §2, the substitution on p.16, here for `M_Q` and the
  relative truncation). The expansion needs `φ` left invariant under `Q(F)`, measurable and
  bounded on compact sets (Arthur's class `B_loc`, the domain of `Λ^{T,Q}`, Arthur 2005, p.73);
  an automorphic form on `Q(F) U_Q(𝔸) \ G(𝔸)` is such a function. So the sum over `SR ⊆ SQ` of
  the integrals in item 2 is the pairing
  `∫ Λ^{T₁ + X, Q} φ(m g) · \overline{ψ(m g)} dm`. This identity holds with Arthur's sign
  `(−1)^{dim 𝔞_{Q'}^Q}` on the summand of `Q' ⊆ Q` in `Λ^{T,Q}` (Arthur 2005, §13, p.73), which
  `relativeTruncation` uses on both sides; the computation is in the Markdown of
  `Langlands.GroupScheme.Rational.ArthurRelativeGammaPrime`. With Lapid's sign
  `(−1)^{dim 𝔞_{Q'}^G}` (2011, p.312) on both sides, the term of `R` would carry the extra factor
  `(−1)^{dim 𝔞_R^Q}`.
- *Exponents.* The exponents are unnormalized (`HasPolynomialOrbit` uses the unnormalized
  action), and those of `ψ` enter conjugated. The term `−2ρ_R` is the modulus factor in the
  Iwasawa decomposition of `M_Q(𝔸)¹` along `R ∩ M_Q`; on `𝔞_R^Q` the form `ρ_R` agrees with the
  half sum of the roots of `𝔞_R` in the unipotent radical of `R ∩ M_Q`. The forms
  `X ↦ κ((X^Q)_{R'})`, `R ⊆ R' ⊆ Q`, are those of Arthur's Lemma 2.2 (`e^{λ(X_Q)}` there),
  for `κ = λ_j + λ̄'_{j'} − 2ρ_R`.
- *The parameter `X`.* `X` ranges over all of `𝔞_0`; only its component in `𝔞_R^Q` matters.
  `T₁` is fixed in the translated chamber.
- *The decompositions.* They need not be minimal: exponents may repeat and summands may vanish.
  Every supplied label enters `A`, so `A` can contain forms outside the allowed exponent set in
  Lapid's formula (11) (see *Use*). Only the constant terms along `R` enter, because
  `Λ^{T₁,R} φ = Λ^{T₁,R} φ_R` (Lapid 2011, p.312) and integration over the unipotent radical of
  `R ∩ M_Q` replaces `ψ` by `ψ_R`.

## Why it is true

The following outline explains the statement; it is not proved here.

1. *Unfolding.* Since `Q(F) = M_Q(F) N_Q(F)` and `N_Q(F) ⊆ R(F)`, the cosets `R(F) \ Q(F)` are
   the cosets `(R ∩ M_Q)(F) \ M_Q(F)`, and the integral over `M_Q(F) \ M_Q(𝔸)¹` of the sum over
   them is the integral over `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` of the summand at `δ = 1`. The absolute
   integrability comes from the rapid decay of `Λ^{T₁,R} φ` on Siegel sets of `M_R` (Arthur
   1980, Lemma 1.4, applied to `M_R`), the moderate growth of `ψ`, and the support property of
   `Γ'^Q_R(·, X)` (Arthur 1981, Lemma 2.1): the component of `H_0(m g) − T₁` in `𝔞_R^Q` stays in a
   compact set.
2. *Constant term of `ψ`.* Write `U_{R,Q} = N_R ∩ M_Q` for the unipotent radical of the
   parabolic subgroup `R ∩ M_Q` of `M_Q`. Then `N_R = U_{R,Q} N_Q`, and the projection
   `R → R ∩ M_Q` with kernel `N_Q` identifies `N_R / N_Q` with `U_{R,Q}`. The functions
   `m ↦ Λ^{T₁,R} φ(m g)` and `m ↦ Γ'^Q_R(H_0(m g) − T₁, X)` on `M_Q(𝔸)¹` are left invariant under
   `U_{R,Q}(𝔸) ⊆ N_R(𝔸)`: `Λ^{T₁,R} φ` is left invariant under `N_R(𝔸)` (Arthur 2005, p.73), and
   `Γ'^Q_R(·, X)` depends on `H_0` only through its projection to `𝔞_R`, which is left invariant
   under `N_R(𝔸)`. So the integral over `(R ∩ M_Q)(F) \ M_Q(𝔸)¹` first integrates `ψ(u m g)`
   over `u ∈ U_{R,Q}(F) \ U_{R,Q}(𝔸)`. Since `ψ` is left invariant under `N_Q(𝔸) = U_Q(𝔸)`,
   this is the integral over `N_R(F) \ N_R(𝔸)`, the constant term `ψ_R(m g)` for the normalized
   measure.
3. *Iwasawa coordinates on `M_Q(𝔸)¹`.* With an Iwasawa maximal compact subgroup `K_Q` of
   `M_Q(𝔸)`, the quotient `(R ∩ M_Q)(F) U_{R,Q}(𝔸) \ M_Q(𝔸)¹` is parametrized by
   `a ∈ A_R(ℝ)^0 ∩ M_Q(𝔸)¹`, `m' ∈ M_R(F) \ M_R(𝔸)¹` and `k ∈ K_Q`, with the measure
   `e^{−2ρ_R^Q(H(a))} da dm' dk`. Here `ρ_R^Q` is the half sum of the roots of `A_R` in
   `U_{R,Q}`; since `H(a) ∈ 𝔞_R^Q`, it can be replaced by `ρ_R` (see *Exponents* above). The
   component of `H_0(a m' k g)` in `𝔞_R^Q` is `H(a)` plus a bounded function of `k`.
4. *The exponential polynomials in `a`.* `Λ^{T₁,R}` commutes with the translations by `a`, and
   `φ_R = ∑ f_j`, `ψ_R = ∑ f'_{j'}` are polynomial multiples of `e^{⟨λ_j, H(a)⟩}` and
   `e^{⟨λ'_{j'}, H(a)⟩}` in `a`. The integral becomes a finite sum of products of integrals over
   `M_R(F) \ M_R(𝔸)¹ × K_Q`, independent of `X`, with the cone integrals
   `∫_{𝔞_R^Q} e^{⟨κ, H⟩} p(H) Γ'^Q_R(H − Y, X) dH`, `κ = λ_j + λ̄'_{j'} − 2ρ_R`, `p` a polynomial
   of degree at most `2n`.
5. *The cone integral.* By Arthur's Lemma 2.2 and a limit argument for the degenerate values of
   `κ` (Lapid 2011, Lemma 1), such an integral is a polynomial exponential function of `X` with
   exponents `X ↦ κ((X^Q)_{R'})`, `R ⊆ R' ⊆ Q`, and degrees bounded by `2n + dim 𝔞_R^Q`. The
   number of exponents is at most `2^{|SQ ∖ SR|} · b²`, which bounds `l` in terms of `b`, `n` and
   the rank of `G`.

## Use

Summing over `SR ⊆ SQ` gives the pairing `(Λ^{T₁+X, Q} φ, ψ)` on `M_Q(F) \ M_Q(𝔸)¹` as a
polynomial exponential function of `X`.

*The set `A`.* The set `A` is formed from the labels of the supplied decompositions, which need
not be minimal. A summand may vanish, or several summands with the same label may cancel; such
labels still contribute forms to `A`. Membership in `PE_{≤ l}(A)` bounds the exponents of `P`
from above, so the statement allows this. Below, the *allowed exponent set in (11)* is the union
of the sums of normalized exponents, the second conjugated, on the right-hand side of Lapid's
formula (11); a pairing in that class may use only part of it. For example, take split `SL₂` over
`ℚ`, `Q = G`, `R = B` and `φ = ψ = 1`, with `φ_B = 1` written as one summand of unnormalized
exponent `0` and `ψ_B = 1` written as that summand plus a zero summand of unnormalized exponent
`ρ_B`. Then `A` contains `X ↦ −ρ_B(X)` (from `R' = B`, as `𝔞_B^G = 𝔞_0`). The allowed exponent
set in (11) consists of `−2ρ_B` (at `B`) and `0` (at `G`) and does not contain `−ρ_B`, since the
normalized exponents of `1` are `−ρ_B` at `B` and `0` at `G`, by (1) on p.311.

*The upper bound by projected ambient exponents.* Group the summands of both decompositions, of
`φ_R` and of `ψ_R`, by exponent and discard the groups that vanish on `G(𝔸)`. The grouped
decompositions satisfy the hypotheses with the same `b` and `n`, and the integral depends only on
`φ_R` and `ψ_R`. So the statement applied to the grouped decompositions gives the same function
of `X`, with exponents among the forms of the nonzero groups. For `R ⊆ R' ⊆ Q`, write
`E_{R'}(φ)` for the multiset of normalized exponents of the constant term `φ_{R'}`, a function on
`G(𝔸)`, defined by (1) on p.311. The forms of the nonzero groups are described by three steps:

- *Transitivity.* The constant term `φ_R` is the constant term of `φ_{R'}` along `R ∩ M_{R'}`, an
  integral over `U_{R,R'} = N_R ∩ M_{R'}`. This integral commutes with left translation by
  `A_{R'}(ℝ)^0`, which centralizes `M_{R'}`. Group the nonzero groups of `φ_R` by the
  restriction `μ` of their exponents to `𝔞_{R'}`. Each such sum is nonzero, since the groups
  have distinct generalized characters of `A_R(ℝ)^0`. It is the component of `φ_R` with
  generalized character `μ` of `A_{R'}(ℝ)^0`, hence the constant term along `R` of the component
  of `φ_{R'}` with that generalized character. So that component is nonzero, and `μ` is an
  unnormalized exponent of `φ_{R'}`.
- *Half-modulus normalization.* The exponents in (1) are normalized by `δ_{R'}^{1/2}`, so they
  are the unnormalized exponents minus `ρ_{R'}`. On `𝔞_{R'}` the form `ρ_R` restricts to
  `ρ_{R'}`: the roots of `𝔞_R` in `U_{R,R'}` vanish on `𝔞_{R'}`, and those in `N_{R'}` restrict,
  with multiplicities, to the roots of `𝔞_{R'}` in `N_{R'}`. So for the exponent `λ_j` of a
  nonzero group, `(λ_j − ρ_R)|_{𝔞_{R'}} = μ − ρ_{R'}` lies in `E_{R'}(φ)`.
- *Conjugation for the second form.* The same holds for `ψ`, whose exponents enter the pairing
  conjugated. Since `ρ_R` is real,
  `λ_j + λ̄'_{j'} − 2ρ_R = (λ_j − ρ_R) + \overline{(λ'_{j'} − ρ_R)}`.
  So the form `relativeGammaTermExponent … SQ SR' R λ_j λ'_{j'}` of a pair of nonzero groups is
  `X ↦ ⟨κ, (X^Q)_{R'}⟩` for some `κ ∈ E_{R'}(φ) + \overline{E_{R'}(ψ)}`. It depends only on the
  restriction of `κ` to `𝔞_{R'}^Q`.

*Comparison with (11) for the Levi pairing.* For fixed `g`, the integral is a pairing of the
functions `φ^g : m ↦ φ(m g)` and `ψ^g : m ↦ ψ(m g)` on `M_Q(F) \ M_Q(𝔸)¹`; for `g ∈ K`, for
example, these are automorphic forms on `M_Q`. Formula (11) for `M_Q` uses the normalized
exponents of the constant terms of `φ^g` and `ψ^g` along the parabolic subgroups `R' ∩ M_Q`,
which are `m ↦ φ_{R'}(m g)` and `m ↦ ψ_{R'}(m g)` (as in step 2 of the outline). Their
exponents on `𝔞_{R'}^Q` are obtained from the components of `φ_{R'}` and `ψ_{R'}` by restricting
them to the slice `M_Q(𝔸)¹ g`, grouping coincident restricted labels and discarding the groups
that vanish on the slice. A component that is nonzero on `G(𝔸)` can vanish on the slice, so the
upper bound above can contain forms outside the allowed exponent set in (11) for `(φ^g, ψ^g)`.
For example, over `ℚ` take `G = SL₂ × SL₂`, `Q = SL₂ × B`, `R = B × B`, `ψ = 1`, and `φ(x₁, x₂)`
the indicator of `|c|_p > |d|_p` for the bottom row `(c, d)` of the `p`-component of `x₂`, for a
fixed prime `p`. Then `φ_R = φ` and `ψ_R = 1` each have the single unnormalized exponent `0`, and
the upper bound contains `X ↦ −α₁(X₁)` (at `R' = R`, with `α₁` the positive root of the first
factor). But `φ` vanishes on `M_Q(𝔸) = SL₂(𝔸) × T(𝔸)`, with `T` the diagonal torus of `SL₂`,
since `c = 0` there; so at `g = 1` the allowed exponent set in (11) is empty.

The statement gives only the upper bound by projected ambient exponents. A comparison with (11)
at fixed `g` uses the slice data instead. The outline above uses the summands only through their
values on `M_Q(𝔸)¹ g`. It can be run with the restricted components, grouped by their labels on
`𝔞_R^Q`, with the groups that vanish on the slice discarded. The transitivity and half-modulus
steps, taken inside `M_Q`, where `ρ_R^Q` restricts to `ρ_{R'}^Q` on `𝔞_{R'}^Q`, then place the
resulting forms in the allowed exponent set in (11) for `(φ^g, ψ^g)`. This refinement is not
part of the statement.

Lapid's formula (11) concerns `(Λ^T φ, Λ^T ψ)` for `T` in the sufficiently regular part of the
positive Weyl chamber. In that range `Λ^T` is a projection, so `(Λ^T φ, Λ^T ψ) = (Λ^T φ, ψ)`
there. Combined with this projection property and the comparison of exponents on the slice, the
statement is the route to formula (11) for the Levi subgroup `M_Q` at `T = T₁ + X` with `T₁ + X`
in the regular range. This follows Arthur (1981, §2) for the kernel of the trace formula. The
statement quantifies over every `X ∈ 𝔞_0`, as the expansion of `Λ^{T₁ + X, Q} φ` holds for every
`X`.

## Scope

The statement concerns the canonical family `ofMaximalSplitTorus`, one pair `R ⊆ Q` of standard
parabolic subgroups and decompositions of the constant terms along `R` only. It gives no formula
for `P`. Nothing is proved here.
