# Truncated Eisenstein families: splitting off the main term in general position

Module `Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermSplittingStatement` states one
proposition, `Langlands.Global.LocalTruncatedEisensteinFamilyMainTermSplittingStatement`. The file
states the proposition and does not prove it.

It imports
the general-position remainder statement for the common parameter and main-term data, and
the polynomial exponential statement for the regularized integrals `I_Q`
(`HasRegularizedTruncatedInnerProduct`) and `truncatedInnerProductExponent`. The latter also
provides the standard parabolic family
`𝓕 = StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν` with its automorphic forms
`𝓕.IsAutomorphicOn`, constant terms `𝓕.constantTerm` and `𝓕.HasPolynomialOrbit`.

[General-position remainder statement](AdelicTruncatedEisensteinFamilyRemainderGeneralPositionStatement.md) ·
[Regularized inner product statement](AdelicRegularizedTruncatedInnerProductPolyExpStatement.md)

The proposition collects what Lapid's first limit argument (2011, §7, pp.323–324) takes from his
§6: the splitting `E_Q = M_Q + ℰ_Q` of the constant terms of Eisenstein series, the exponents of
the three cross pairs of parts, and the value at `ω = 0` of the main part `J_1(T, ω)`.

## The proposition

The proposition quantifies over the same data through `C` as
`LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement` and uses the same definitions
of `Λ`, `denom` and `mainTerm`. The splitting uses `𝓕`, `Kinf` and `Δ0` to express constant terms
and their expansions. The remainder statement uses `μQ`, `ΛE` and `ΛE'` for the quotient measure and
the two truncations in `J(T)`. There is a subgroup `K` of
`G(𝔸)` with the four conditions of `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`
such that the conclusion holds for all the quantified data, including `D`, `hρ`, `hK₀`, `hK`,
two holomorphic families `E = ∑_l b_l E_P(v_l)` and `E' = ∑_l b'_l E_{P'}(v'_l)` with domains
`DE`, `DE'`, the expansions `∑_a coeff S t a · ψ S t a` of the intertwined families with domains
`DM`, `DM'`, and a compact set `C` of pairs `x` of coordinates with equal central components and
parameters `λ = i e(x.1) ∈ DE ∩ DM`, `λ' = i e(x.2) ∈ DE' ∩ DM'`. Write `W` for the set of pairs
with equal central components, `K_∞ = K ∩ G(F_∞)` (`Kinf`) and `𝒜_Q` for
`𝓕.IsAutomorphicOn hsmooth Kinf rho Q`, and index the standard parabolic subgroups `Q` by
`SQ = Δ_0^Q ⊆ Δ_0` (`Q = 𝓕.finsetIndex SQ`).

The conclusion: there are

- a finite set `A₀` of real linear forms on `V T`, each nonzero and of the form
  `∑_{α ∈ Δ_0} y_α · eval T α` with all `y_α ≤ 0`, as in the target proposition;
- natural numbers `bnd` (a bound for the numbers of exponents) and `nd` (a bound for the degrees),
  a constant `c₀`, a function `bound₀ : V T → ℝ` and a set `Z` of pairs of coordinates,

such that every `x ∈ W` lies in the closure of `W ∖ Z`, and such that for every `x ∈ C` with
`x ∉ Z` at which no denominator `denom S t t' λ λ'` vanishes:

1. `E(λ)` and `E'(λ')` lie in `𝒜_G`.
2. There are functions `M_Q`, `ℰ_Q`, `M'_Q`, `ℰ'_Q` on `G(𝔸)` (`φM`, `φE`, `ψM`, `ψE`, indexed by
   `SQ`) and, for every standard index `S`, numbers of exponents `kM`, `kE`, `kM'`, `kE'`,
   exponents `lamM`, `lamE`, `lamM'`, `lamE'` in `X^*(P_S) ⊗ ℂ` and functions `fM`, `fE`, `fM'`,
   `fE'`, such that for every `SQ ⊆ Δ_0`:
   - all the numbers of exponents are at most `bnd`;
   - `M_Q`, `ℰ_Q`, `M'_Q`, `ℰ'_Q` lie in `𝒜_Q`, and the constant terms of the Eisenstein series
     along `Q` split as `E(λ)_Q = M_Q + ℰ_Q` and `E'(λ')_Q = M'_Q + ℰ'_Q`;
   - for every `S` with `P_S ⊆ Q` (`S ≤ 𝓕.finsetIndex SQ`), the constant terms of the four parts
     along `P_S` are the sums `∑_j fM SQ S j`, …, of functions with
     `𝓕.HasPolynomialOrbit S (lamM SQ S j) nd (fM SQ S j)`, …, that is, generalized
     eigenfunctions of `𝔄_S` with unnormalized exponent `lamM SQ S j` and polynomial part of degree
     at most `nd`;
   - for the three cross pairs `(M_Q, ℰ'_Q)`, `(ℰ_Q, M'_Q)` and `(ℰ_Q, ℰ'_Q)`, and every exponent
     `ν₁` of the first part and `ν₂` of the second part along the same `P_S ⊆ Q`, the form
     `truncatedInnerProductExponent … S ν₁ ν₂`, that is `T ↦ ⟨ν₁ + ν̄₂ − 2ρ_S, (T^G)_S⟩`, has real
     part in `A₀` and imaginary part bounded by `bound₀`: `|Im(…)(X)| ≤ bound₀ X` for all `X`.
3. For every `T` with `c₀ < α(T)` for all simple relative roots `α`, there are values `v_Q` with
   `HasRegularizedTruncatedInnerProduct … SQ T M_Q M'_Q 0 v_Q` for all `SQ ⊆ Δ_0` (the
   meromorphic continuation of `I_Q(M_Q, M'_Q, τ̂_Q, T, ω)` is holomorphic at `ω = 0` with value
   `v_Q`), and

   `∑_{SQ ⊆ Δ_0} (−1)^{|Δ_0| − |SQ|} v_Q = mainTerm T λ λ'`.

The data `A₀`, `bnd`, `nd`, `c₀`, `bound₀` and `Z` are chosen after `C` and do not depend on `x`;
the parts `M_Q`, `ℰ_Q`, … and their exponents depend on `x`. The sign `(−1)^{|Δ_0| − |SQ|}` is
Lapid's `(−1)^{dim 𝔞_Q^G}`, since `dim 𝔞_Q^G = |Δ_0 ∖ Δ_0^Q|`.

Nothing is asserted about the exponents of the pair `(M_Q, M'_Q)`: their real parts may be `0`.

## Sources

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein` (volume PDF; PDF page = printed page
+ 9):

- §2, pp.311–312: `𝒜_G`, `𝒜_P`, the multisets of exponents `E_P(φ)` (each exponent counted
  `deg Q_i + 1` times), and the working hypothesis on the holomorphy of `E(·, φ, λ)` and of the
  intertwining operators as functions with values in automorphic forms.
- §6, Proposition 4, p.321: the constant term of `E_P(φ, λ)` along `Q` is
  `∑_{w ∈ _QΩ_P} E^Q_{Q_w}(M(w, λ)φ_{P_w}, wλ)`.
- §6, p.322, the fibre formula preceding (12) and the splitting in (12).
  `E_P(φ, λ)_Q = M_Q(φ, λ) + ℰ_Q(φ, λ)` with
  `M_Q(φ, λ) = ∑_{w ∈ Ω(P;Q)} E^Q_{Q_w}(M(w, λ)φ, wλ)`. By (13), for `R ⊆ Q`, the exponents
  of `ℰ_Q(φ, λ)` along `R` lie in `⋃ [w(E_{P_w}(φ) + λ)]_R` over
  `w ∈ ι_{Q,R}^{-1}(_QΩ_P ∖ Ω(P;Q))`,
  by analytic continuation wherever `E_P(·, φ, λ)` and the `M(w, λ)φ`, `w ∈ Ω(P;Q)`, are regular.
- §6, Lemma 6, p.322, and Corollary 2, p.323: there is a constant `k` such that for `λ` outside the
  singular hyperplanes of `E(·, λ)` and of the intertwining operators, and all `R ⊆ Q ⊆ G`, the
  multiset `E_R(M_Q(φ, λ)) ∪ E_R(ℰ_Q(φ, λ))` has at most `k` elements and lies in the ball of
  radius `‖λ‖ + k`; the real parts of `E_R(M_Q(φ, λ))` and of `E_R(ℰ_Q(φ, λ))`, over all
  `λ ∈ i𝔞_P^*`, form finite subsets of the closure of `𝔞_{R,−}^*`, and the second does not
  contain `0`.
- §6, Proposition 5, p.323: if `P` or `P'` is proper, the regularized integral of
  `E_P(φ, λ) · conj(E_{P'}(φ', λ'))` over `G \ G(𝔸)¹` vanishes for `(λ, λ')` in general position.
- §7, p.324 gives `J(T) = J_1(T, ω) + J_2(T, ω)` with
  `J_1(T, ω) = ∑_Q (−1)^{dim 𝔞_Q^G} I_Q(M_Q(φ(λ), λ), M_Q(φ'(λ'), λ'), τ̂_Q, T, ω)`.
  For `(λ, λ')` in general position, Lapid computes `J_1(T, ω)` as a sum over `Q`, `w ∈ Ω(P;Q)` and
  `w' ∈ Ω(P';Q)` of Levi regularized inner products of the right-translated relative Eisenstein
  series, integrated over `K` and multiplied by
  `vol(𝔞_Q^G / L_Q) e^{⟨wλ + w'conj(λ') + ω, T_Q⟩} / ∏_{α ∈ Δ_Q} ⟨wλ + w'conj(λ') + ω, α^∨⟩`.
  General position gives holomorphy at `ω = 0`. Proposition 5 eliminates the terms induced from
  proper parabolics of the Levi at zero, giving `J_1(T, 0) = M(T)`.

Provenance: derived. The proposition is the conjunction of these results of Lapid, read for the
data of `LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement`, with the parts of the
constant terms given by their finite exponent expansions rather than by Lapid's formulas.

## Derivation

- **Parts and automorphy.** For `λ` in the domain of holomorphy, `E(λ)` is the value of the
  meromorphic continuation of `∑_l b_l(λ) E_P(v_l, λ)`, an automorphic form (Lapid's working
  hypothesis, §2). The main part `M_Q` is a finite sum of Eisenstein series on the Levi of `Q`
  induced from `M(w, λ)v_l`, hence lies in `𝒜_Q`. The constant term `E(λ)_Q` lies in `𝒜_Q`, so
  `ℰ_Q = E(λ)_Q − M_Q` does as well. The parts of a combination are the combinations of the
  parts of the `v_l`, with coefficients `b_l(λ)`.
- **Expansions.** The fibre formula on p.322 applied to the summands of (12) gives the constant
  term `(M_Q)_R` along `R = P_S ⊆ Q` as
  `∑_{s ∈ ι_{Q,R}^{-1}(Ω(P;Q))} E^R_{R_s}(·, M(s, λ)φ_{P_s}, sλ)`, where `ι_{Q,R}` comes from
  `R ∖ G / P → Q ∖ G / P` on double cosets and `φ_{P_s}` is the constant term of the inducing form
  along `P_s`. Formula (13) bounds the exponents of `(ℰ_Q)_R`. Grouping the generalized
  eigencomponents (Lapid's decomposition (1)) gives the finite expansions with polynomial
  orbits. In `HasPolynomialOrbit`, the unnormalized exponent `ν = μ + ρ_S` corresponds to
  Lapid's exponent `μ`. Corollary 2 applied to the finitely many `v_l` and `v'_l` gives the
  uniform bounds `bnd` and `nd` on the numbers of exponents and the degrees.
- **Cross pairs.** `truncatedInnerProductExponent … S ν₁ ν₂` is
  `T ↦ ⟨(ν₁ − ρ_S) + conj(ν₂ − ρ_S), (T^G)_S⟩`, Lapid's `μ₁ + μ̄₂` composed with `T ↦ (T^G)_S`.
  Its real part is `Re μ₁ + Re μ₂`. In a cross pair, one of `μ₁`, `μ₂` is an exponent of an
  `ℰ`-part. By Corollary 2 both real parts lie in finite subsets, independent of the imaginary
  parameters, of the closed cone spanned by the negatives of the simple roots of `𝔞_S^*`, and the
  real part of the `ℰ`-exponent is not `0`. The closed cone contains no line, so the sum is not
  `0`. On `𝔞_0`, the restriction to `𝔞_S` of a simple root `α ∉ Δ_0^S` is `α` plus a combination
  with nonnegative coefficients of `Δ_0^S`, so the sum is `∑_{α ∈ Δ_0} y_α α` with all `y_α ≤ 0`.
  The finite set of these sums is `A₀`. The imaginary parts lie in a ball of radius
  `‖λ‖ + ‖λ'‖ + 2k`, and `λ`, `λ'` stay bounded for `x ∈ C`; so `bound₀ X = ρ‖X‖` for a norm on
  `V T` and a constant `ρ` serves for all `x ∈ C`.
- **The value at `ω = 0`.** For `(λ, λ')` in general position, Lapid's computation of
  `J_1(T, ω)` shows that each `I_Q(M_Q, M'_Q, τ̂_Q, T, ω)` is holomorphic at `ω = 0`: the Levi
  integrals are holomorphic there, and so is every factor `1 / ∏⟨wλ + w'conj(λ') + ω, α^∨⟩`. By
  Proposition 5 for the Levi subgroups `M_Q`, the terms with `w ∉ Ω(P, Q)` or `w' ∉ Ω(P', Q)`
  vanish at `ω = 0`, and the others give the terms of the main term. The main term
  `mainTerm T λ λ'` of the Lean statement is Lapid's `M(T)` for the holomorphic families, as
  explained in the Markdown of `LocalTruncatedEisensteinFamilyRemainderPolyExpStatement`; its
  denominators `denom S t t'` are the products `∏⟨wλ + w'conj(λ'), α^∨⟩` for the terms that survive.
  The threshold `c₀` is the regularity of `T` needed for Lemma 5 and the decomposition of §7.
- **The excluded set.** The general-position loci exclude the singular hyperplanes of the
  Eisenstein series and intertwining operators, the zeros of `⟨wλ + w'conj(λ'), α^∨⟩` for terms
  eliminated by Proposition 5, and the exceptional parameters of Proposition 5. The derivation
  for `LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement` explains how the closed
  exceptional loci of empty interior in Lapid's parameter space pull back to `W`. Taking `Z`
  to be the union of these pullbacks gives the required density of `W ∖ Z` in `W`. The hypothesis
  on `x` also excludes the zeros of the denominators of the surviving main-term summands.
- **Central components.** The common central component of `λ` and `λ'` is treated as in the
  Markdown of `LocalTruncatedEisensteinFamilyRemainderPolyExpStatement` (section *Derivation for
  holomorphic families*).

## Role

The module
[`Langlands.Global.AdelicTruncatedEisensteinFamilyRemainderGeneralPositionReduction`](AdelicTruncatedEisensteinFamilyRemainderGeneralPositionReduction.md)
proves `LocalTruncatedEisensteinFamilyRemainderGeneralPositionStatement` from this proposition,
Lapid's Lemma 1 and the statements on the regularized integrals `I_Q` (their basic properties and
Lapid's Lemma 5). There the cross pairs give `J_2(T, ω)`, whose exponents are controlled by
the second item through Lemma 5 (2), and the third item gives the limit of `J_1(T, ω)` as
`ω → 0`.
