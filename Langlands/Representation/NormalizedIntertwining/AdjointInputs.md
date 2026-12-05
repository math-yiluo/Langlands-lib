# The two inputs of the adjoint property of normalized intertwining operators

This module states two propositions, `UnnormalizedAdjointStatement` and
`UnitaryPairFactorConjugationStatement`, and the proposition `AdjointReductionStatement`
that together they imply `AdjointStatement` (module
`Langlands.Representation.NormalizedIntertwining.Adjoint`). It proves none of the three.
The notation is that of the modules `Basic`, `NormalizingFactor`, `Normalized` and `Adjoint`
of `Langlands/Representation/NormalizedIntertwining/`, whose definitions are used unchanged.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed p. 607: `r(σ, π, s)` is the product over `(i, j) ∈ inv(σ)` of
  `L(s_i - s_j, π_i × π̌_j) (L(1 + s_i - s_j, π_i × π̌_j) ε(s_i - s_j, π_i × π̌_j, ψ))⁻¹`,
  `N(σ, π, s) = r(σ, π, s)⁻¹ M(σ, π, s)`, and property (4) is printed
  "l'adjoint de (σ, π, s) est N(σ⁻¹, ρπ̌, −σs̄)" (the letter `N` before `(σ, π, s)` is
  missing in the print). Printed p. 608: "Le (4) est immédiat". In the Numdam scan the
  PDF page is the printed page minus 603.

  The printed formula mixes two notations. Its representation argument is a
  contragredient, `π̌` preceded by a letter that reads as ρ; read as σ, it is `σπ̌`, the
  argument of the bilinear adjoint. Its parameter `−σs̄` is conjugated, the parameter of
  the sesquilinear adjoint. The two adjoints are the following. For the bilinear
  pairing of `I(π̌, −s)` with `I(π, s)`, the adjoint of `N(σ, π, s)` is an operator on
  `I(σπ̌, −σs)`. For unitary blocks and the sesquilinear pairing of `I(π, −s̄)` with
  `I(π, s)` built from the invariant Hermitian forms (conjugate-linear in the first
  variable), the adjoint is an operator on `I(σπ, −σs̄)`. The invariant forms identify the
  complex conjugate of `π_i` with `π̌_i`, and this identification conjugates the twist
  together with the inducing representation: it carries the complex conjugate of
  `I(σπ, −σs̄)` onto `I(σπ̌, −σs)`. So the two readings correspond to each other, but the
  printed pair `(ρπ̌, −σs̄)` is literally neither; even with ρ read as σ, `I(σπ̌, −σs̄)` is
  neither the bilinear dual `I(σπ̌, −σs)` nor the sesquilinear one `I(σπ, −σs̄)` (for
  `m = 2` blocks of rank one these three spaces can have three different central
  characters). `AdjointStatement` takes the sesquilinear reading: the adjoint of
  `N(σ, π, s)` is `N(σ⁻¹, σπ, −σs̄)` for the sesquilinear pairings of the compact
  pictures. This is the reading in which MW use (4) for one datum in §II.3, printed
  p. 647: "L'opérateur N(w_p, s) a pour adjoint N(w_p, −w_p s̄)", whence a
  `G(𝔸)`-invariant sesquilinear form on `I(J_p, −conj(z(s))) × I(J_p, z(s))`.
- F. Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), 297–355. Section 2.4,
  printed p. 328, computes by a change of variables that the adjoint of the unnormalized
  operator `A(ν, π, w)`, for the pairing of `I(ν, π)` with `I(-ν̄, π)`, is the integral
  `A(-w(ν̄), w(π), w⁻¹)`, the representative of `w⁻¹` being the inverse of that of `w`;
  Proposition 2.4.2 (printed p. 330, for irreducible admissible unitary `π`) and its
  Corollary (printed p. 331) state this. Proposition 3.1.4 (b) (printed p. 336) deduces
  `𝒜(ν, π, w)* = 𝒜(-w(ν̄), w(π), w⁻¹)` for the operators `𝒜 = C_χ A` normalized by the
  local coefficients.
- F. Shahidi, *Local coefficients and normalization of intertwining operators for GL(n)*,
  Compositio Math. 48 (1983), 271–295; the PDF page is the printed page minus 270. Section 3
  (printed p. 288) fixes an irreducible unitary non-degenerate representation `π` of
  `M(F)`, puts `L(s, π, w) = ∏_i L(s, π_{i,1} × π̃_{i,2})` over a reduced decomposition of
  `w` (3.1), and at `ν = 0` defines the normalizing factor
  `r(π, w, χ) = C_χ(0, π, θ, w) L(1, π, w)/L(1, π̃, w)` (3.2), which contains the local
  coefficient `C_χ`. The normalized operator is `𝒶(0, π, w) = r(π, w, χ) A(0, π, w)`
  (3.3, printed p. 289), with `A` the unnormalized integral; equivalently
  `𝒶(0, π, w) = [L(1, π, w)/L(1, π̃, w)] 𝒜(0, π, w)` with `𝒜 = C_χ A` the operator of
  Shahidi (1981). The introduction (printed p. 272) writes the same factor as
  `r(π, w, χ) = ∏_i ε(0, π_{i,1} × π̃_{i,2}, χ) L(1, π_{i,1} × π̃_{i,2})/L(0, π_{i,1} × π̃_{i,2})`,
  where the monomials `ε(s, π_{i,1} × π̃_{i,2}, χ)`, obtained from the local coefficients,
  are Langlands' root numbers: it is the normalizing factor conjectured by Langlands.
  Theorem 3.1 (b), printed p. 289, states `𝒶(0, π, w)* = 𝒶(0, w(π), w⁻¹)`. Its proof uses,
  for unitary `π_1`, `π_2`, the identity
  `conj L(s, π_1 × π_2) = L(s̄, π̄_1 × π̄_2) = L(s̄, π̃_1 × π̃_2)` to show that the conjugate
  of the ratio `L(1, π, w)/L(1, π̃, w)` of the second expression is the corresponding
  ratio for `(w(π), w⁻¹)`, and concludes by Proposition 3.1.4 (b) of Shahidi (1981) for
  `𝒜`. This comparison of L-factors alone concerns the ratio multiplying `𝒜`; the root
  numbers in `r` are part of `C_χ` and are handled by Proposition 3.1.4 (b).
- H. Jacquet, I. I. Piatetskii-Shapiro and J. A. Shalika, *Rankin–Selberg convolutions*,
  Amer. J. Math. 105 (1983), 367–464; the PDF page is the printed page minus 365.
  Theorem (2.7), printed p. 391, for representations `π` of `G_r` and `π'` of `G_t` of
  Whittaker type: the integrals `Ψ(s, W, W', Φ)`, `W ∈ 𝒲(π; ψ)`, `W' ∈ 𝒲(π'; ψ̄)`, span a
  fractional ideal of `ℂ[q^{-s}, q^s]` generated by `L(s, π × π') = 1/P(q^{-s})`,
  `P(0) = 1`, and part (iii) is the functional equation defining the monomial
  `ε(s, π × π', ψ)`. (2.12), printed p. 403: `L(s, π × σ)` does not depend on `ψ`, and
  `L(s, π × σ) = L(s, σ × π)`, `ε(s, π × σ, ψ) = ε(s, σ × π, ψ)`. (9.4), printed p. 458:
  the L-factors of the standard modules of Langlands' type, and through them those of
  arbitrary irreducible representations.

The two inputs split MW's "immediate" argument into its analytic part and its part about
local factors. Their precise forms differ from Shahidi's statements in two ways, both
derived below from the Library's definitions: MW divide the unnormalized operator `M` by
`r(σ, π, s)`, whose ε-factors appear explicitly rather than through a local coefficient,
and their conjugation produces signs; and the Library's representative of `σ⁻¹` is a Tits
lift, not the inverse of that of `σ`, which produces a left translation by an element `t`
of the block Levi. The two effects cancel in the reduction.

## `UnnormalizedAdjointStatement`

Data: a p-adic field `F` with its canonical topological datum, a block shape
`N = N_1 + ⋯ + N_m`, smooth blocks `π_i` (no irreducibility, admissibility or central
character) with invariant positive definite Hermitian forms `h_i` (`InvariantPositiveForm`),
`σ ∈ S_m`, a form `H` on `⊗_i V_{π_{σ⁻¹ i}}`, conjugate-linear in the first and linear in
the second variable, with `H(⊗ v_i, ⊗ w_i) = ∏_i h_{σ⁻¹ i}(v_i, w_i)`, a Haar measure `μ` on
`K = GL_N(O_F)` (on its Borel sets), an additive Haar measure `μ_F` on `F` (on its Borel
sets), and `s ∈ ℂ^m`.

Hypotheses (the only ones; there is no convergence-region hypothesis):
`A : I(π, s) → I(σπ, σs)` is the intertwining integral of `σ` for `μ_F`
(`IsIntertwiningIntegral μ_F σ π s A`: for every `f`, `(A f)(g) = ∫_{N_σ} f(w_σ⁻¹ n g) dn`
weakly, the scalar integrands being integrable against every smooth functional), and
`A' : I(σπ, -σs̄) → I(σ⁻¹σπ, σ⁻¹(-σs̄))` is the intertwining integral of `σ⁻¹` for the shape
`σB`, the blocks `σπ`, the parameter `-σs̄` (coordinate `i` equal to `-conj(s_{σ⁻¹ i})`) and
the same `μ_F`.

Conclusion: for every `f ∈ I(π, s)` and `g ∈ I(σπ, -σs̄)`,

`∫_K H(g(k), (A f)(k)) dμ(k) = ∫_K H((A' g)(k), f(t k)) dμ(k)`,

where `t = w_{σ⁻¹} w_σ` is the product of `weylRepresentative (permutedShape B σ) σ⁻¹` and
`weylRepresentative B σ`, and on the right `(A' g)(k) ∈ ⊗_i V_{π_{σ⁻¹ σ i}}` and
`f(t k) ∈ ⊗_i V_{π_i}` are moved to `⊗_i V_{π_{σ⁻¹ i}}` by the reindexings of the tensor
factors (Mathlib's `PiTensorProduct.reindex`), as in `AdjointStatement`.

Derivation of this form. It is the change of variables of Shahidi (1981), §2.4, for the
Library's operators. The Weyl representatives are the Tits lifts of the coordinate
permutations (module `Basic`): `w_σ` is the Tits lift of the permutation `τ` moving block `j`
of `B` onto block `σ j` of `σB`, and `w_{σ⁻¹}` that of `τ⁻¹`. So `w_{σ⁻¹} = t w_σ⁻¹`, and `t`
is diagonal with entries `±1`, constant on the blocks of `B`: on the coordinates of block `i`
it is `(-1)^{e_i}`, where `e_i` is the sum of the sizes `N_j` of the blocks `j` such that
`{i, j}` is inverted by `σ`. For `B = (N_1, N_2)` and `σ = (1 2)`,
`w_σ = [[0, I_{N_2}], [(-1)^{N_2} I_{N_1}, 0]]`,
`w_{σ⁻¹} = [[0, I_{N_1}], [(-1)^{N_1} I_{N_2}, 0]]` and
`t = diag((-1)^{N_2} I_{N_1}, (-1)^{N_1} I_{N_2})`.

Put `Ψ(x) = H(g(w_σ x), f(x))` (with the reindexing of `f(x)`). Since `g` is left invariant
under the radical of `σB` and `f` under the radical `U` of `B`, the left side is
`∫_K ∫_{U' ∩ Ū} Ψ(u k) du dk`, with `U' = w_σ⁻¹ U_{σB} w_σ`. Since `t` lies in the centre
of the block Levi, has square one and acts unitarily for the forms `h_i`,
`Ψ(t x) = Ψ(x)`, and the right side is `∫_K ∫_{U ∩ Ū'} Ψ(u k) du dk`. Both unipotent groups
carry the images of the product measures of `μ_F` on their matrix coordinates. The function
`Ψ` is left invariant under `U ∩ U'` and transforms on the left under the Levi by the
modulus of its action on `U ∩ U'`, and both double integrals are its integral over
`M(U ∩ U') \ G`, computed through `P_B` and through `w_σ⁻¹ P_{σB} w_σ`. The two
computations give the same normalization, because `U` and `U'` have the same dimension and
the intersections of the two parabolics with `K` have the same volume
`vol(M ∩ K) μ_F(O_F)^{dim U}`; so no constant depending on `μ_F` or `μ` appears. The
argument uses only the invariance of the forms, so no irreducibility is assumed. When the
blocks have central characters with `π_i(-1) = c_i`, `f(t k) = (∏_i c_i^{e_i}) f(k)`, and
this sign is `∏_{(i,j) ∈ inv(σ)} c_i^{N_j} c_j^{N_i}`.

## `UnitaryPairFactorConjugationStatement`

Data: a p-adic field `F`, a unitary additive character `ψ`, a Haar measure `ν` on `F`
self-dual for `ψ`, ranks `n`, `t`, and irreducible admissible unitarizable smooth
representations `π` of `GL_n(F)` and `π'` of `GL_t(F)` in the universe `max uF uV` of the
Rankin–Selberg factors.

Conclusion, two parts, for the relations `IsBlockPairLPolynomial` and
`IsBlockPairEpsilonFactor` of the module `NormalizingFactor` (both `False` when a rank is
zero) and the smooth contragredients `π̃`, `π̃'`:

1. If `L(s, π × π̃') = 1 / P(q^{-s})` and `L(s, π' × π̃) = 1 / P'(q^{-s})`, then `P'` is the
   polynomial `P` with conjugated coefficients (`P.map (starRingEnd ℂ)`).
2. If `π(-1) = c` and `π'(-1) = c'` (the actions of the central element `-1`),
   `ε(s, π × π̃', ψ) = a q^{-ms}` and `ε(s, π' × π̃, ψ) = a' q^{-m's}`, with `e = (a, m)` and
   `e' = (a', m')`, then `m' = m` and `a' = c^t c'^n ā`.

Derivation of this form. Write `ξ̄` for the complex conjugate of a representation `ξ` (the
same operators on the conjugate vector space), and `ψ_a(x) = ψ(ax)`, so that `ψ̄ = ψ_{-1}`.

Generic pairs (JPSS). If `W ∈ 𝒲(ξ; ψ)` then `W̄ ∈ 𝒲(ξ̄; ψ̄)`. For representations `ξ`, `η`
of Whittaker type, conjugating the integrals of Theorem (2.7) gives
`conj Ψ(s, W, W', Φ) = Ψ(s̄, W̄, W̄', Φ̄)`, the integrals of the pair `(ξ̄, η̄)` for the
character `ψ̄`. Since `|-1| = 1`, the measure self-dual for `ψ̄` is `ν`, and the Fourier
transform of `Φ̄` for `ψ̄` is the conjugate of that of `Φ` for `ψ`. So the ideal of
`(ξ̄, η̄)` is the conjugate of that of `(ξ, η)` and, since `L` does not depend on the
character (2.12), `L(s, ξ̄ × η̄) = conj L(s̄, ξ × η)`: if `L(s, ξ × η) = 1/P(q^{-s})`, then
`L(s, ξ̄ × η̄) = 1/P̄(q^{-s})`, with `P̄` the polynomial with conjugated coefficients.
Conjugating the functional equation (2.7) (iii) gives
`ε(s, ξ̄ × η̄, ψ̄) = conj ε(s̄, ξ × η, ψ)`. Replacing `ψ` by `ψ_a` replaces each Whittaker
function by its left translate by a diagonal element (the change of variables of (2.12));
carried through (2.7) (iii) with `a = -1`, where the self-dual measure is again `ν`, this
gives, for ranks `n` and `t`, `ε(s, ξ × η, ψ̄) = ω_ξ(-1)^t ω_η(-1)^n ε(s, ξ × η, ψ)`,
with signs `±1`. The symmetry (2.12) exchanges the two members in both factors.

Unitarizable representations. The invariant positive definite Hermitian form of an
irreducible admissible unitarizable `π` maps `π̄` isomorphically onto `π̃`, and similarly
`π' ≅ conj(π̃')`. Conjugation carries a Langlands datum, its standard module and its
Langlands quotient to the conjugate datum (conjugated blocks, the same real exponents),
its standard module and its quotient. So the Langlands data of `π̃` are the conjugates of
those of `π`, and those of `π'` are the conjugates of those of `π̃'`.

Part 1. At positive ranks `IsBlockPairLPolynomial` is `RankinSelberg.IsLanglandsPairLPolynomial`:
both members are quotients of standard modules of tempered Langlands data, and for every
such pair of data the JPSS factor of the two standard modules (JPSS (9.4)) is
`1/P(q^{-s})`. For data of `π` and of `π̃'` with standard modules `ξ` and `η`, the pair
`(π', π̃)` has the data with standard modules `η̄` and `ξ̄`, and
`L(s, η̄ × ξ̄) = L(s, ξ̄ × η̄) = 1/P̄(q^{-s})`. So `P' = P̄`, which is part 1. In terms of the
representations this is `conj L(s, π × π̃') = L(s̄, π̃ × π') = L(s̄, π' × π̃)`, whose first
equality is the identity of Shahidi (1983), printed p. 289, for the pair `(π, π̃')`.

Part 2. At positive ranks `IsBlockPairEpsilonFactor` is
`RankinSelberg.IsLanglandsPairEpsilonFactor`: for every pair of square-integrable
Langlands data of the two members, the product of the factors `ε(s, Δ_k × Δ'_l, ψ)` of their
essentially square-integrable blocks is `a q^{-ms}`. For data of `π` with blocks `Δ_k` of
rank `n_k` and of `π̃'` with blocks `Δ'_l` of rank `t_l`, the pair `(π', π̃)` has the data
with blocks `Δ̄'_l` and `Δ̄_k`, and by the generic identities
`ε(s, Δ̄'_l × Δ̄_k, ψ) = ε(s, Δ̄_k × Δ̄'_l, ψ) = ω_{Δ_k}(-1)^{t_l} ω_{Δ'_l}(-1)^{n_k} conj ε(s̄, Δ_k × Δ'_l, ψ)`.
The central character of a Langlands quotient is that of its standard module, the product
of the central characters of the blocks, and `ω_{π̃'}(-1) = c'⁻¹ = c'`. So the product of
the signs over `k` and `l` is `ω_π(-1)^t ω_{π̃'}(-1)^n = c^t c'^n`, and
`ε(s, π' × π̃, ψ) = c^t c'^n conj(a q^{-m s̄}) = c^t c'^n ā q^{-ms}`, which is part 2.

These signs do not appear in Shahidi (1983), whose normalization multiplies the ratio of
L-factors with `𝒜 = C_χ A`, whose adjoint is given by Proposition 3.1.4 (b) of Shahidi
(1981); MW divide `M` by a factor with explicit ε-factors, whose conjugation has to be
computed. Both Library relations determine the factor uniquely; the statement concerns
exactly the relations `IsBlockPairLPolynomial` and `IsBlockPairEpsilonFactor`, which are
the ones in MW's normalizing factor in `NormalizingFactor`.

## `AdjointReductionStatement`

`UnnormalizedAdjointStatement.{uF, max uF uV}` and
`UnitaryPairFactorConjugationStatement.{uF, uV}` imply `AdjointStatement.{uF, uV}`. The
universe of the first input is `max uF uV` because the blocks of `AdjointStatement` live in
that universe.

Derivation. This is MW's argument for (4). Let `A = den(χ_s)⁻¹ num(s)` and
`A' = den'(χ_{s'})⁻¹ num'(s')`, `s' = -σs̄`, be values of normalized presentations, related by
`IsNormalizedPresentation` to unnormalized presentations `P₀`, `P₀'` for the measure of `ν`
and to pair factors `L, e` and `L', e'`. Under the bijection `(i, j) ↦ (σ j, σ i)` from
`inv(σ)` onto `inv(σ⁻¹)`, the pair factors of `σπ` are those of `π_j × π̃_i`, and the
parameter differences of `s'` are the conjugates of those of `s`. The blocks of
`AdjointStatement` are irreducible admissible with invariant positive forms, so they are
unitarizable and, by Schur's lemma, have central characters; put `c_i = π_i(-1)`. The second
input then gives that the numerator of `r(σ⁻¹, σπ, s')` is the conjugate of that of
`r(σ, π, s)`, and that its denominator is `∏_{inv(σ)} c_i^{N_j} c_j^{N_i}` times the
conjugate of that of `r(σ, π, s)`. On the cone where both `P₀` and `P₀'` are convergent
integrals, the first input then shows that
`r_num(s) (conj(den'(χ_{s'})) ⟨g, num(s) f⟩ - den(χ_s) ⟨num'(s') g, f⟩) = 0` for the
`K`-pairings, the sign of `t` cancelling that of the ε-factors. Both pairings are Laurent
polynomials in the `q^{-s_i}` on the fixed compact picture (the numerators are polynomial on
the compact chart), and `r_num` does not vanish identically on the cone, so the bracket
vanishes for every `s`; at the given `s` it gives `⟨g, A f⟩ = ⟨A' g, f⟩`.
