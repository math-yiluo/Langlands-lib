# Truncated Eisenstein families: the remainder of the asymptotic formula

Module `Langlands.Global.AdelicTruncatedEisensteinFamilyRemainderPolyExpStatement` states one
proposition, `Langlands.Global.LocalTruncatedEisensteinFamilyRemainderPolyExpStatement`. The file
states the proposition and does not prove it.

## The proposition

The binders are those of
[`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`](AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement.md),
copied word for word up to the end of the `let` definitions of its second conjunct, with three
changes: the second conjunct is no longer in parentheses; the binders `r`, `gen` of the cone
generators (with their positivity hypothesis), which only enter the conclusion, are omitted; and
the standard index type is written `ArthurTruncation.StandardIndex` in full, because the imported
module `Langlands.Global.AdelicLeadingCuspidalComponents` (which supplies `polynomialFunctions`)
also declares a `Langlands.Global.StandardIndex`. The elaborated binders are those of the source
proposition, so a proof of it can apply this proposition to its own data. So
the proposition asserts, for every number field `F`, connected reductive `G`, maximal split torus
`i`, generic cocharacter `ν`, the existence of a subgroup `K` of `G(𝔸)` with the same four
conditions (`IsMaximalCompactSubgroup F G K`, `P_0(𝔸)K = G(𝔸)`, `Q(𝔸)K = G(𝔸)` for every standard
`Q`, compatibility with the positive torus of every Siegel setup) such that for all `D`, `hρ`,
`hK₀`, `hK` and all data of the asymptotic formula — the realization `rho`, sections `π S`, Haar
measures `μM S`, coordinates `e S` and cutoffs `β S`, central directions `c`, the measure `μ₁` and
section `s`, the two holomorphic families `E = ∑_l b_l E_P(v_l)` and `E' = ∑_l b'_l E_{P'}(v'_l)`
with their domains of holomorphy `DE`, `DE'`, the Weyl data `Ω`, `w`, `cw` (and `Ω'`, `w'`, `cw'`),
the expansions `∑_a coeff S t a · ψ S t a` of the intertwined families with domains `DM`, `DM'`,
and a compact set `C` of pairs of coordinates with equal central components and parameters in
`DE ∩ DM`, `DE' ∩ DM'` — the following holds, with `J(T)` the integral over `G(F) \ G(𝔸)¹` of
`ΛE T (i e(x.1)) · conj (ΛE' T (i e(x.2)))` and `M(T) = mainTerm T (i e(x.1)) (i e(x.2))`:

- there is a finite set `A` of real linear forms `a : V T →ₗ[ℝ] ℝ` with every `a ≠ 0` and
  `a = ∑_{α ∈ Δ_0} y_α · eval T α` for some `y` with all `y_α ≤ 0` (`simpleFinset ν hG hi` is
  `Δ_0`), so that `A` is a finite subset of the closed cone spanned by the negatives of the simple
  roots, not containing `0`;
- there are an integer `l` and a constant `c₀` such that for every `x ∈ C` at which no
  denominator `denom S t t'` of the main term vanishes, there are `p`, exponents
  `λ_j : V T →ₗ[ℝ] ℂ` (`lam j`), degrees `deg_j` and functions
  `P_j ∈ polynomialFunctions (V T) (deg_j)` (complex polynomial functions of degree at most
  `deg_j`), `j < p`, with

  - the real part `v ↦ Re λ_j(v)` of every exponent in `A`,
  - `∑_j (deg_j + 1) ≤ l`,
  - `J(T) − M(T) = ∑_j P_j(T) e^{λ_j(T)}` for every `T ∈ V T` with `c₀ < α(T)` for all simple
    relative roots `α`.

In Lapid's notation, the remainder `R(T) = J(T) − M(T)` agrees on the translated chamber
`{T : α(T) > c₀ for all α ∈ Δ_0}` with an element of `PE_{≤ l}(A + i𝔞_0^*)` (Lapid 2011, §4,
p.316: at most `l` exponents counted with multiplicity `deg P + 1`), with `A`, `l` and `c₀` the
same for all `x ∈ C`. The count `∑_j (deg_j + 1) ≤ l` is equivalent to Lapid's: the `λ_j` need not
be distinct and the `P_j` may vanish, but collecting equal exponents gives a polynomial of degree at
most `max deg_j` for each distinct exponent, so the multiset of exponents of the sum has at most `l`
elements; conversely Lapid's normal form, with distinct exponents and nonzero polynomials, is a
representation as above. Polynomial exponential functions on Lapid's space `𝔞_0^G` become such
functions on `V T` by composition with the projection, and the real parts `∑ y_α α` vanish on the
central directions. Only the real parts of the exponents are restricted; their imaginary parts may
depend on `x`.

## Sources

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in: On
Certain L-Functions, Clay Math. Proc. 13 (2011), pp. 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein` (volume PDF; PDF page = printed page
+ 9):

- §3, p.313: Proposition 1 and formula (2); §5.1, p.318: "Henceforth `T` will always denote a
  sufficiently regular element in the positive Weyl chamber of `𝔞_0^G`", the convention under
  which Lapid's polynomial exponential statements in `T` are made.
- §4, p.315: polynomial exponential functions and the multiset `E(f)` of exponents, each `λ`
  counted `deg P_λ + 1` times; p.316: the class `PE^V_{≤ l}(A)` and Lemma 1 (closedness under
  pointwise limits when `A` is compact).
- §5, Lemma 5(2), p.321: for `φ, ψ ∈ A_P`, outside the singular hyperplanes, the function
  `T ↦ I_P(φ, ψ, χ_C, T, ω)` is polynomial exponential with exponents in
  `⋃_{R ⊆ Q ⊆ P} (ω_Q + E_R(φ) + conj(E_R(ψ)))`, where `conj` (Lapid's bar) acts on each exponent
  of the second multiset, matching the conjugated second factor of the inner product. The
  exponents are thus shifted by `ω_Q`, and conjugation leaves the real parts of the exponents of
  `ψ` unchanged.
- §6, Corollary 2, p.323: for `φ ∈ A^2_P` there is a constant `k` such that for every
  `λ ∈ 𝔞_{P,ℂ}^*` outside the singular hyperplanes of `E(·, λ)` and of the intertwining operators,
  and all `R ⊆ Q ⊆ G`, the multiset `E_R(M_Q(φ, λ)) ∪ E_R(E_Q(φ, λ))` of exponents of the leading
  and non-leading parts of the constant term along `Q` has at most `k` elements and lies in the
  ball of radius `‖λ‖ + k` around `0` in `𝔞_{Q,ℂ}^*`. Moreover, the real parts of
  `E_R(M_Q(φ, λ))` and of `E_R(E_Q(φ, λ))`, taken over all imaginary `λ ∈ i𝔞_P^*`, form finite
  subsets of the closure of `𝔞_{R,−}^*`, and the second of these sets (the non-leading part) does
  not contain `0`.
- §7, (14), p.324: Lapid assumes that `ω ∈ i𝔞_0^*` is in general position. Since `ω` is imaginary,
  the shift by `ω_Q` does not change the real parts of the exponents. By Corollary 2 and Lemma
  5(2), the part `J_2(T, ω)` of the truncated inner product then lies in
  `PE_{≤ l}(A + B_{‖ω‖+‖λ‖+‖λ'‖+l}(i𝔞_0^*))`. Here `B_a(i𝔞_0^*)` is the ball of radius `a` around
  `0`, `A` is a finite set contained in the closure of the negative cone `𝔞_{0,−}^*`, and `l` is
  an integer, both independent of `λ`, `λ'` and `ω`. Lapid writes `0 ∉ A ⊆` the closure of
  `𝔞_{0,−}^*`; the open cone `𝔞_{0,−}^*` of p.318 has strictly negative coefficients on all simple
  roots. The closed cone is the condition `y_α ≤ 0` of the proposition.
- §7, pp.324–325: `J_1(T, ω)` is holomorphic at `ω = 0` with value the main term. For a sequence
  `ω_n` in `i𝔞_0^*` converging to `0` outside the singular hyperplanes of `J_1(T, ω)` and
  `J_2(T, ω)`, this gives `R(T) = lim J_2(T, ω_n)`. Lemma 1 then puts `R(T)` in
  `PE_{≤ l}(A + B_{‖λ‖+‖λ'‖+l}(i𝔞_0^*))` for `(λ, λ')` in general position. For arbitrary
  `(λ, λ')` the same follows by a second limit, using the continuity of `J` and of `M` in the
  parameters. Lapid then applies Lemma 3 (p.317) to
  this family to obtain the uniform error term of Proposition 1.

## Derivation for holomorphic families

Lapid states this for the Eisenstein series of one inducing vector `φ ∈ A^2_P` (and `φ'`), with
`φ` depending smoothly on `λ` in a finite-dimensional space. The proposition here is the
corresponding statement for the holomorphic combinations `E(λ) = ∑_l b_l(λ) E_P(v_l, λ)` of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`. As explained in the Markdown of
[`LocalTruncatedEisensteinFamilyUniformInnerProductStatement`](AdelicTruncatedEisensteinUniformAsymptoticsStatement.md),
the families take values in the span of the finitely many `v_l` (resp. `v'_l`), and the exponents
of a combination lie among those of the `v_l`, so Corollary 2 applied to the `v_l`, `v'_l` gives
one bound for the number of exponents and one finite set of real parts; the argument of §7 then
gives `A` and `l` independent of the parameters. Lapid's parameters lie in `i(𝔞_P^G)^*` and
`i(𝔞_{P'}^G)^*`; here `i e(x.1)` and `i e(x.2)` lie in `i𝔞_P^*` and `i𝔞_{P'}^*` with a common
central component `μ`. As explained in the same Markdown, on `G(𝔸)¹` this is the case of the
shifted families `φ(· + μ)`, `φ'(· + μ)`, which again take values in the spans of the `v_l`,
`v'_l`, so the same `A` and `l` serve for all `μ`; in the main term the central components cancel.
The threshold `c₀` is the regularity of `T` for which the decomposition `J = J_1 + J_2` of §7
(from Lemma 5 and the constant term formula (12)) is valid; it does not depend on the parameters.

The proposition asserts the polynomial exponential form only at points of `C` where every
denominator of the main term is nonzero, which is where the main term of the Lean statement is
given by Lapid's formula. Near such a point the finite main term is continuous in the parameters.
Every coefficient `coeff S t a` that occurs in it is subject to the hypothesis
`IsMeromorphicInCoordinatesOn (coeff S t a) DM`. That hypothesis makes `DM` open in linear
coordinates and `coeff S t a` holomorphic on it, and the parameter of the point lies in `DM`. The
same holds for `coeff'` and `DM'`. If no coefficient `coeff S t a` exists, for example when
`k = 0`, the proposition imposes no condition on `DM` beyond membership, and none is needed: the
sums over the coefficients are then empty and the main term is identically zero. The same holds
for `coeff'` and `DM'` when, for example, `k' = 0`. Each denominator is continuous and nonzero near
the point. The second limit of §7 needs only this continuity, not the smoothness of the main term
across its singular hyperplanes (Lapid's appeal to Arthur 1982 at the top of p.325). The
proposition does not bound the imaginary parts of the exponents, which Lapid's statement controls
by `‖λ‖ + ‖λ'‖ + l`; with this omission the conclusion is weaker than Lapid's.

## Role

The proposition is an input for the uniform error term of the second conjunct of
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`. Lapid derives that uniformity from
Lemma 3 (§4, p.317), applied to the family `R(λ, λ', T)` for `(λ, λ')` in a compact set. The
lemma assumes a set of exponents that is compact in the complex dual space, with real parts
negative on the generators of the cone (p.316), and a bound for the family itself on a
neighbourhood of a point. The proposition supplies neither directly: it does not bound the
imaginary parts of the exponents, and a local bound for `R = J − M` would require a bound for
`M`, whose denominators may approach zero on `C`.

The uniform error term can instead be obtained by a splitting form of the decay argument, which is
not Lapid's Lemma 3. Its inputs are this proposition and a bound for `J` on a neighbourhood of a
point, uniform for `x ∈ C`. The main term `M(T)` is a sum of `e^{⟨Λ, T⟩}` with `Λ` imaginary, the
number of terms not depending on `x`, while every exponent of `R` has real part in `A`, negative
on the positive chamber. Separating the two kinds of exponents along a ray (the exponentials with
imaginary exponents are inverted on decaying sequences) bounds `R` on the translated cone from the
bound for `J = M + R` alone, without bounding `M`.
