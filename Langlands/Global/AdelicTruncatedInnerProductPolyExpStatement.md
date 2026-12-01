# Inner products of truncated automorphic forms on the norm-one quotient

`Langlands.Global.TruncatedInnerProductPolyExpStatement` states Lapid's formula (11) directly
on `G(F) \ G(𝔸)¹`, with a uniform regularity threshold and a uniform polynomial degree budget.
Its exponent `truncatedInnerProductExponent` is the relative exponent at `Q = G`. The relative
statement integrates over the isomorphic Levi quotient `M_G(F) \ M_G(𝔸)¹`, while this statement
uses `normOneTruncation` on the quotient of `G` itself.

## Exponents

Write `𝓕 = StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν` for the canonical family,
`P_S = 𝓕.P S` for a standard parabolic, and `𝔞₀ = V T`. The torus is `T` in Lean, and `t`
denotes the truncation parameter. For complex character parameters `x, y` of `P_S`, the form
`truncatedInnerProductExponent F i ν hG hi hν D S x y : V T →ₗ[ℝ] ℂ` is
`relativeTruncatedInnerProductExponent F i ν hG hi hν D (simpleRelativeRoots i ν) S x y`.
It sends `t` to

`⟨x + ȳ − 2ρ_S, (t^G)_S⟩`, with `t^G = t − t_G`.

The projection `t_G` is `ArthurRelative.levelProjection` for `simpleRelativeRoots i ν`.
It takes values in the central directions `𝔞_G`, and `t^G` lies in the coroot span `𝔞₀^G`.
The map `(·)_S = toCharacterDual F i ν S.1` evaluates the restrictions of the rational
characters of `P_S` to the torus. The pairing is `complexParameterPairing F P_S`, the
bar is `parameterConj F P_S`, and `ρ_S = halfModulusParameter F P_S` is half the
parameter of the adjoint determinant character of `P_S`.

The labels `x` and `y` in `HasPolynomialOrbit` are unnormalized. Lapid's exponents are
`x − ρ_S` and `y − ρ_S`. In (11) the second exponent is conjugated along with the
second form. Since `ρ_S` is real, the phase is `x + ȳ − 2ρ_S`. Lapid uses the truncation
parameter in `𝔞₀^G`. Here `t` ranges over `𝔞₀`. The cutoff `τ̂_{P_S}^G` depends on the
`𝔞_{P_S}^G` component, so `normOneTruncation` depends on `t` through `t^G`.
Composing the exponents with this projection gives forms on all of `𝔞₀`.

## Quantifiers and integral

Fix a number field `F`, a connected reductive group `G`, a maximal split torus `i` with
generic cocharacter `ν`, the reflection data `D`, and the bijectivity `hρ` of the restriction
of real characters of the minimal standard parabolic to the torus. The subgroup `K` satisfies
the four conditions of `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`. It is maximal
compact, satisfies Iwasawa decomposition for the minimal standard parabolic (`hK₀`) and for
every standard parabolic, and is compatible with the positive torus of every algebraic Siegel
setup. Also fix the closed matrix embedding `rho`, the smooth structure `hsmooth`, and a
Haar measure `μ₁` on `G(𝔸)¹`. Let `μQ` be its quotient measure on `G(F) \ G(𝔸)¹` and let
`K_∞ = K ∩ G(F_∞)`.

There is `c₀ : ℝ` such that for every `b, n : ℕ` there is a budget `l : ℕ`. These choices
apply to all `φ, ψ` satisfying `𝓕.IsAutomorphicOn hsmooth K_∞ rho 𝓕.top` and all expansions

`𝓕.constantTerm S φ = ∑_{j < k S} f S j` and
`𝓕.constantTerm S ψ = ∑_{j' < k' S} f' S j'`

along every standard index `S`, with `k S, k' S ≤ b`. The summands satisfy
`𝓕.HasPolynomialOrbit S (lam S j) n (f S j)` and
`𝓕.HasPolynomialOrbit S (lam' S j') n (f' S j')`. This bounds the degree of each orbit of
the positive split component after division by its character, uniformly in the base point.
The expansions allow repeated labels, zero summands, and cancellation.

Let `A` consist of the forms
`truncatedInnerProductExponent F i ν hG hi hν D S (lam S j) (lam' S j')`
for every `S` and pair of summands at that `S`. There is `P : V T → ℂ` in
`IsPolyExpWithin A l` such that

`∫_{G(F) \ G(𝔸)¹} Λ^t φ(q) · conj(Λ^t ψ(q)) dμQ(q) = P t`

whenever `α(t) > c₀` for every simple relative root of `G`. Here `Λ^t` is
`normOneTruncation hG hi D hK₀ hρ t` on the restriction of each form to `G(𝔸)¹`.
The Lean integral evaluates the truncations on the representative `q.out` of each quotient
point. The condition `IsPolyExpWithin A l P` expresses `P` as a sum of polynomial multiples
of exponentials with exponents in `A`, with the sum of their degree bounds plus one per term
at most `l`. With the group data and Haar measure fixed, `c₀` works for all bounds, forms,
and expansions. Only `b` and `n` further enter the choice of `l`.

## Origin of the uniform statement

Take a fixed sufficiently regular `t₁ ∈ 𝔞₀^G` and write `t^G = t₁ + X` in
`t₁ + 𝔞₀^{G,+}`. Arthur's truncation identities and decay estimates reduce the pairing to
`∫ Λ^t φ · conj(ψ)` by moving one truncation across the pairing and using idempotence.
The translate of the chamber is fixed by the group data. A common bound on the simple roots
of `t` places `t^G` in this translate, since these roots vanish on `𝔞_G`.

Arthur's identity for `τ̂_P(H − t₁ − X)` in terms of the compactly supported kernels
`Γ'_R(H − t₁, X)` allows regrouping the truncation by the larger parabolic `R ⊇ P`.
Unfolding the regrouped expression takes the constant term `ψ_R` against a fixed relative
truncation of `φ_R`. Separating the Levi quotient and compact variables from the split
height gives integrals of the form

`∫_{𝔞_R^G} exp(⟨λ + conj(λ') − 2ρ_R, H⟩) p(H) Γ'_R(H − t₁, X) dH`,

where the two orbit polynomials give `deg p ≤ 2n` and `−2ρ_R` comes from the Iwasawa
measure. Arthur's Fourier formula expresses these integrals as polynomial exponentials in
`X` with phases obtained by restricting `λ + conj(λ') − 2ρ_R` to `𝔞_{R'}^G` for `R' ⊇ R`.
Their rational coefficients have denominators formed from finitely many root-coordinate
factors. Differentiating to insert `p` raises their pole order by a bound in terms of `n`.
The compact support makes the integral entire in the phase parameter. At a denominator zero,
take the constant Laurent coefficient along a transverse line. The Taylor coefficients of
the exponential then contribute additional polynomial degree bounded by that pole order.
The number of terms is bounded by the parabolic family and the input length `b`.

For `R ⊆ R'`, transitivity of constant terms expresses `φ_R` as a further constant term
of `φ_{R'}`. That averaging commutes with the action of the split center of `M_{R'}`.
Uniqueness of the exponential orbit expansions therefore places each surviving restricted
label of `φ_R` among the supplied labels of `φ_{R'}`. The same argument applies to `ψ`
before conjugation. The half-modulus restricts from `ρ_R` to `ρ_{R'}` along this center.
Thus the surviving phases are represented by the forms in `A` after the shift by `t₁`
and pullback along `t ↦ t^G`. The uniform budget is the bound needed for Lapid's Lemma 1.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), pp. 309–331. Formula (11) is on printed p. 321 (PDF p. 330).
  The normalization is on printed p. 311, the truncation formula on p. 312, and
  `PE^V_{≤ l}(A)` on pp. 315–316. Source `lapid-2011-asymptotic-inner-product-truncated-eisenstein`,
  SHA-256 `760161175f57a28d2e05de1f5638bc205d33123ae95f67ce4296b4b651fa950b`.
  [Clay Mathematics Proceedings](https://www.claymath.org/library/proceedings/cmip013c.pdf#page=330)
- E. Lapid and J. Rogawski, *Periods of Eisenstein series: the Galois case*,
  Duke Math. J. 120 (2003), pp. 153–226, Proposition 8.4.1, as cited by Lapid for (11).
  [Publisher DOI](https://doi.org/10.1215/S0012-7094-03-12016-5)
- J. Arthur, *A trace formula for reductive groups II*, Compositio Math. 40 (1980),
  §1, especially Lemma 1.3 and the orthogonal projection remark, pp. 91–92, and the
  decay estimates leading to Lemma 1.4, pp. 92–96.
  Source `arthur-1980-trace-formula-reductive-groups-II`, SHA-256
  `12f250ae40730909b8cc1e9c0d679840fd0e57676f2772800f8688c125b6440f`.
  [Numdam](https://www.numdam.org/item/CM_1980__40_1_87_0/)
- J. Arthur, *The trace formula in invariant form*, Ann. of Math. 114 (1981),
  §2, pp. 13–16, especially Lemmas 2.1–2.2 on the support and Fourier transform of `Γ'_R`.
  Source `arthur-1981-trace-formula-invariant-form`, SHA-256
  `6bdf32990eb33b6d02a7bd858ace66fc85cebe2e97dca1a4be082afd958d3a43`.
  [Clay Mathematics Institute](https://www.claymath.org/library/cw/arthur/pdf/10.pdf#page=13)
