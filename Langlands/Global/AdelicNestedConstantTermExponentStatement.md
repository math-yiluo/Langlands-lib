# Exponents of nested constant terms

Module `Langlands.Global.AdelicNestedConstantTermExponentStatement`, namespace
`Langlands.Global`. It states two propositions, `NestedConstantTermExponentStatement` and
`NestedExponentPairingStatement`, and proves nothing. Its imports, all in the Library:

- `Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement`, for the setting
  of the canonical family and, through its imports, `parameterConj`,
  `complexParameterPairing`, `toCharacterDual` and `ArthurRelative.levelProjection`;
- `Langlands.Global.AdelicStandardParabolicFamilyConstruction`, for the canonical family
  `StandardParabolicFamily.ofMaximalSplitTorus`;
- `Langlands.Global.AdelicExponentPolynomials`, for `HasPolynomialOrbit`;
- `Langlands.Global.AdelicHarishChandraDecomposition`, through whose imports
  `Langlands.Global.AdelicLeadingCuspidalComponents` provides `IsAutomorphicOn` and
  `constantTerm`;
- `Langlands.Global.AdelicNestedExponentRestriction`, for `nestedExponentRestrict`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), 309–331, registered as
  `lapid-2011-asymptotic-inner-product-truncated-eisenstein` (printed page `n` is PDF page
  `n + 9`):
  - §2, printed p.311, formula (1) and the definition of `𝓔_P(φ)`: `φ ∈ 𝒜_P` is written as
    `∑_i e^{⟨λ_i, H_P(g)⟩} Q_i(H_P(g)) ψ_i(g)` with distinct `λ_i ∈ 𝔞_{P,ℂ}^*`, nonzero
    polynomials `Q_i` on `𝔞_P` and nonzero `ψ_i ∈ 𝒜_P^n`. Read literally, with a single
    polynomial and a single coefficient function for each exponent, such an expression need not
    exist: for `G = P = GL_1` over `ℚ`, `H` the logarithm of the idele norm and `χ` a nontrivial
    idele class character of finite order that is trivial on the positive reals,
    `φ = 1 + H χ` has the single exponent `0`, but `φ(a_t x)` is `1 + t` or `1 − t` (for
    `H(a_t) = t` and `x` of norm one with `χ(x) = ±1`), and these are not multiples of one
    polynomial. Formula (1) is therefore read with the terms of each exponent grouped, as in
    Mœglin–Waldspurger I.3.2: the summand of `λ_i` is
    `e^{⟨λ_i, H_P(g)⟩} ∑_Q Q(H_P(g)) ψ_{i,Q}(g)`, a finite sum over `Q` in a fixed basis of
    homogeneous polynomials on `𝔞_P` with `ψ_{i,Q} ∈ 𝒜_P^n`. The exponents `λ_i` with nonzero
    grouped summand and these grouped summands are unique, and so are the `ψ_{i,Q}` for the
    fixed basis. `𝓔_P(φ)` is the multiset of these `λ_i`, each counted one plus the largest
    degree of a basis polynomial `Q` with `ψ_{i,Q} ≠ 0` (Lapid's `deg Q_i + 1`), and
    `𝓔_P(φ) = 𝓔_P(φ_P)` for `φ ∈ 𝒜`. Since `ψ(ag) = δ_P(a)^{1/2} ψ(g)` for `ψ ∈ 𝒜_P^n` and
    `a ∈ A_M`, Lapid's exponent `λ` is normalized: it corresponds to the unnormalized exponent
    `κ = λ + ρ_P` of the Library's `HasPolynomialOrbit`;
  - §4, printed pp.314–315: a polynomial exponential function on a real vector space `V` is a
    finite sum `∑_i e^{⟨λ_i, v⟩} P_i(v)`; it is determined by its restriction to any nonempty open
    subset, its decomposition with distinct `λ_i` and nonzero `P_i` is unique, and
    `PE_V(A)` denotes those whose exponents (each `λ_i` counted `deg P_i + 1` times) lie in
    the multiset `A`;
  - §5.1, printed p.318, just before Proposition 3: from there on, the truncation parameter `T`
    is always a sufficiently regular element of the positive Weyl chamber of `𝔞_0^G`;
  - formula (11), printed p.321, in the proof of Lemma 5 (2), under this convention: for
    `φ, ψ ∈ 𝒜`, the function `T ↦ ∫_{G\G(𝔸)¹} Λ^T φ(g) \overline{Λ^T ψ(g)} dg`, for `T`
    sufficiently regular in the positive Weyl chamber, agrees with a polynomial exponential
    function on `𝔞_0^G` with exponents in `⋃_P (𝓔_P(φ) + \overline{𝓔_P(ψ)})`. The agreement is
    only claimed on that region; the polynomial exponential function itself is defined on all
    of `𝔞_0^G`. Lemma 5 (2) applies (11) to the Levi subgroups `M_Q`, with the same condition on
    the truncation parameter; for `M_Q` the exponents are `λ + μ̄` with `λ ∈ 𝓔_{R'}(φ)`,
    `μ ∈ 𝓔_{R'}(ψ)` for the standard parabolic subgroups `R' ⊆ Q`, that is
    `κ + κ̄' − 2ρ_{R'}` in unnormalized exponents.
- J. Arthur, *The trace formula in invariant form*, Ann. of Math. (2) 114 (1981), 1–74,
  registered as `arthur-1981-trace-formula-invariant-form` (PDF page = printed page), §2,
  Lemma 2.2, p.15 (its formula is printed at the top of p.16): the Fourier transform of
  `H ↦ Γ'_P(H, X)` is `∑_{Q ⊇ P} (−1)^{dim(A_P/A_Q)} e^{λ_Q(X)} θ̂_P^Q(λ)^{−1} θ_Q(λ)^{−1}`, where
  `λ_Q` is the projection of `λ` onto `𝔞_{Q,ℂ}^*`, so that `λ_Q(X) = λ(X_Q)` with `X_Q` the
  projection of `X` onto `𝔞_Q`. The forms `X ↦ λ(X_Q)` are where the projections of the second
  statement come from.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press, 1995, registered as `moeglin-waldspurger-1995-cuspidal-components`, I.3.1
  (pp. 40–41): the smooth functions on `A_M` killed by an ideal of finite codimension of the
  algebra of `A_M` are the linear combinations of `a ↦ a^λ Q(log_M a)`, with these functions
  forming a basis, `Q` running through a fixed basis of homogeneous polynomials; I.3.2
  (pp. 41–42): the decomposition of an automorphic form on `U(𝔸) M(k) \ G` along `A_M` that
  this basis gives, with one `A_M`-invariant coefficient function for each pair `(λ, Q)`, and
  its uniqueness.

Provenance: derived. Neither source states the two propositions. The first is the comparison,
used without comment when exponents of constant terms along different parabolic subgroups are
matched (as in Lapid's formula (11)), between the exponents of `φ_R` along `A_R` and those of
`φ_{R'}` along the smaller split component `A_{R'}`; it is formulated here for arbitrary, not
necessarily minimal, decompositions as they occur in the Library's `HasPolynomialOrbit`
hypotheses. The second records that the Library's restriction of parameters
(`nestedExponentRestrict`), its pairing with `𝔞_0` (`toCharacterDual`) and Arthur's
projections (`levelProjection`) fit together as the usual identification of `𝔞_{R'}^*` with a
subspace of `𝔞_R^*`.

## `NestedConstantTermExponentStatement`

For every number field `F`, affine group scheme `G` over `F` (locally of finite type), standard
parabolic family `fam`, smooth structure `hsmooth` of relative dimension `d`, subgroup `Kinf` of
`G(F_∞)` and matrix representation `rho : G → GL_N`, and for standard indices `Q`, `R`, `R'`
with `hRR' : R ≤ R'` and `R' ≤ Q` (standard parabolic subgroups `R ⊆ R' ⊆ Q`):

let `φ : G(𝔸) → ℂ` satisfy `fam.IsAutomorphicOn hsmooth Kinf rho Q φ` (an automorphic function
on `Q(F) U_Q(𝔸) \ G(𝔸)`). Suppose

- `fam.constantTerm R φ = ∑_{κ ∈ s} c κ` for a finite set `s` of complex character parameters of
  `R` and functions `c κ` with `fam.HasPolynomialOrbit R κ n (c κ)` for `κ ∈ s` (so the
  exponents `κ` of the summands are distinct);
- `fam.constantTerm R' φ = ∑_{j < k} f j` with `fam.HasPolynomialOrbit R' (ex j) n' (f j)` for
  parameters `ex j` of `R'` (not necessarily distinct).

Then for every `κ ∈ s` with `c κ ≠ 0` there is `j` with
`fam.nestedExponentRestrict hRR' κ = ex j`.

`HasPolynomialOrbit R κ n f` says that for every `g`, on the positive split component `A_R` of
`R`, the unnormalized left translate of `f` at `g`, multiplied by `a^{−κ}`, is a polynomial of
degree at most `n` in `log a`. `nestedExponentRestrict hRR' κ` is the parameter of `R'` whose
pullback to `A_{R'}` is the pullback of `κ` along `A_{R'} → A_R → R` (Library theorem
`parameterRestrict_nestedExponentRestrict`). In the language of Lapid's formula (1), with the
terms of each exponent grouped: if `λ` is an exponent of `φ_R` along `A_R` whose grouped
summand is nonzero, then its restriction to `A_{R'}` is an exponent of `φ_{R'}`. (The statement is about unnormalized exponents; it
gives the same for Lapid's normalized ones because `ρ_R` restricts to `ρ_{R'}`, Library theorem
`nestedExponentRestrict_halfModulusParameter`.)

The hypotheses on `c` and `f` are pointwise identities of functions; neither the `c κ` nor the
`f j` are assumed to be automorphic or measurable. The degrees `n` and `n'` are arbitrary, and
`f` may contain vanishing summands or repeated exponents.

### Why it is true

The following outline explains the statement; nothing is proved here.

1. *Transitivity.* `φ_R = (φ_{R'})_R`, since `U_R = U_{R'} ⋊ (U_R ∩ M_{R'})` for the unipotent
   radicals and the constant term along `R` integrates over `U_R(F) \ U_R(𝔸)` in two steps.
2. *Annihilating `φ_{R'}`.* For `a ∈ A_{R'}` and a parameter `μ` of `R'` let
   `D_μ(a) = S(a) − a^μ`, where `S(a) f = f(a ·)` is the unnormalized left translation by `a`
   (`unnormalizedAction`). If `f` has a polynomial orbit of degree at most `n'` with exponent
   `μ`, then `D_μ(a)^{n'+1} f = 0`. The translations commute, so for any choice of points
   `a_j ∈ A_{R'}` the operator `D = ∏_j D_{ex j}(a_j)^{n'+1}` annihilates `φ_{R'} = ∑_j f j`.
3. *Passing to the constant term along `R`.* Write `U_R = U_{R'} · (U_R ∩ M_{R'})`. A point
   `a ∈ A_{R'}` is central in `M_{R'}`, so it commutes with `U_R ∩ M_{R'}`, and it normalizes
   `U_{R'}(𝔸)`, under which `φ_{R'}` and its translates are left invariant. For such a function
   `h` and `u ∈ U_R(𝔸)` this gives `h(a u g) = h(u a g)`, so the constant term along `R`
   commutes with `S(a)` on such functions, without a modulus factor, and
   `D φ_R = (D φ_{R'})_R = 0`, that is, `∑_{κ ∈ s} D (c κ) = 0`.
4. *Uniqueness along `A_R`.* Each `D (c κ)` again has a polynomial orbit along `A_R` with
   exponent `κ`, and the `κ ∈ s` are distinct, so every `D (c κ)` vanishes (uniqueness of the
   decomposition, Mœglin–Waldspurger I.3.1–I.3.2; Library
   `eq_zero_of_sum_eq_zero_of_hasUnnormalizedExponent`).
5. *Conclusion.* Restricted to `A_{R'}`, `c κ` has a polynomial orbit with exponent
   `nestedExponentRestrict hRR' κ` (Library `nestedPolynomialOrbitRestriction`). If this
   parameter differed from every `ex j`, one could choose each `a_j` with
   `a_j^{ex j} ≠ a_j^{nestedExponentRestrict κ}` (parameters of `R'` are detected by their
   values on positive points of `A_{R'}`: the second part of the Library theorem
   `eisensteinPositiveParameters`); then each factor `D_{ex j}(a_j)` is injective on
   functions with a polynomial orbit of exponent `nestedExponentRestrict κ`, since on the
   polynomial it acts as a nonzero scalar plus a nilpotent operator, so `D (c κ) = 0` would
   force `c κ = 0`.

## `NestedExponentPairingStatement`

For every number field `F`, affine group scheme `G` over `F` (locally of finite type), torus
`i : T → G` that is a maximal split torus (`hi`) of the connected reductive `G` (`hG`), generic
cocharacter `ν` (`hν`), with the canonical family
`𝓕 = StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν`, reflection data `D`, standard
indices `S ≤ S'` (`h`; standard parabolic subgroups `R = 𝓕.P S ⊆ R' = 𝓕.P S'`) and complex
character parameter `z` of `R`:

1. as real-linear forms on `𝔞_0 = V T`,
   `Y ↦ ⟨z, (Y_{R'})_R⟩` equals `Y ↦ ⟨z|_{A_{R'}}, Y_{R'}⟩`; in Lean,
   `(complexParameterPairing F R z) ∘ toCharacterDual F i ν S.1 ∘ ArthurRelative.levelProjection
   hG hi ν D S'.1 = (complexParameterPairing F R' (𝓕.nestedExponentRestrict h z)) ∘
   toCharacterDual F i ν S'.1`;
2. `𝓕.nestedExponentRestrict h (parameterConj F R z) =
   parameterConj F R' (𝓕.nestedExponentRestrict h z)`.

Here `levelProjection … S'.1` is the projection `Y ↦ Y_{R'}` of `𝔞_0 = 𝔞_0^{R'} ⊕ 𝔞_{R'}` onto
`𝔞_{R'}` (along the span of the coroots of `Δ_0^{R'}`), `toCharacterDual F i ν S.1` is the map
`𝔞_0 → 𝔞_R = Hom(X(R), ℝ)`, `H ↦ (χ ↦ ⟨χ|_T, H⟩)`, `complexParameterPairing` is the pairing of
`X(R) ⊗ ℂ` with `𝔞_R`, and `parameterConj` conjugates the scalar factor of `X(R) ⊗ ℂ`. On the
right of item 1 the projection to `𝔞_{R'}` is not needed, because characters of `R'` vanish on
the coroots of `Δ_0^{R'}`.

### Why it is true

1. For `z = s ⊗ χ` and `z' = nestedExponentRestrict h z = ∑_k s_k ⊗ χ'_k`, the left side at `Y`
   is `s ⟨χ|_T, Y_{R'}⟩` and the right side is `∑_k s_k ⟨χ'_k|_T, Y⟩ = ∑_k s_k ⟨χ'_k|_T, Y_{R'}⟩`,
   since `χ'_k|_T` vanishes on the coroots of `Δ_0^{R'}`. The split component `A_{R'}` of the
   canonical family lies in `T`, and `𝔞_{R'}` is spanned by its real cocharacters. By the
   defining property of `nestedExponentRestrict`, `s χ` and `∑_k s_k χ'_k` have the same
   restriction to `A_{R'}`, so their restrictions to `T` agree on `𝔞_{R'}`. The Library's
   `parabolicSpacesComparison` (the kernel of `toCharacterDual F i ν S'.1` is the span of the
   coroots of `Δ_0^{R'}`) and `positiveTorusSplitComponent` (a positive real point of `T` on
   which the roots of `Δ_0^{R'}` are trivial has the same image in `G(𝔸)` as a point of the
   positive split component of `R'`) give these facts in the form needed.
2. `nestedExponentRestrict` is the composite of the pullback of parameters along
   `A_{R'} → A_R → R` and the inverse of the pullback along `A_{R'} → R'`. Both pullbacks are
   `ℂ ⊗ (pullback of characters)`, so they commute with conjugation of the scalar factor, and
   so does the inverse of a bijective one.

## Use

Arthur's `Γ'` expansion of a truncated pairing on `M_Q(F) \ M_Q(𝔸)¹` produces, for each pair
`R ⊆ R' ⊆ Q`, exponents of the form `X ↦ ⟨κ + κ̄' − 2ρ_R, ((X − X_Q)_{R'})_R⟩`, with `κ`, `κ'`
exponents of the constant terms `φ_R`, `ψ_R` (Arthur 1981, Lemma 2.2, for the forms
`λ(X_{R'})`). With item 1 of the second statement applied to `z = κ + κ̄' − 2ρ_R` and
`Y = X − X_Q`, item 2, and the Library theorem `nestedExponentRestrict_halfModulusParameter`
(`ρ_R` restricts to `ρ_{R'}`), such a form equals
`X ↦ ⟨κ|_{A_{R'}} + \overline{κ'|_{A_{R'}}} − 2ρ_{R'}, (X − X_Q)_{R'}⟩`. The first statement
shows that, after grouping the decomposition of `φ_R` by exponents and dropping the vanishing
groups, `κ|_{A_{R'}}` and `κ'|_{A_{R'}}` are exponents of `φ_{R'}` and `ψ_{R'}`. Together these
identify the exponents with exponents allowed by Lapid's formula (11) for `M_Q` (whose
polynomial exponential function agrees with the truncated pairing for truncation parameters
sufficiently regular in the positive Weyl chamber), attached to `R'`.

## Scope

The first statement is for an arbitrary standard parabolic family and compares only the
exponents that occur with a nonzero summand; it says nothing about degrees or about which
exponents of `φ_{R'}` arise. The second statement is for the canonical family only.
