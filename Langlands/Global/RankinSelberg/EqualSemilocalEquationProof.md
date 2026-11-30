# Proof: the semi-local functional equation of the equal-rank partial Whittaker integrals

Module `Langlands.Global.RankinSelberg.EqualSemilocalEquationProof`. The theorem

```lean
theorem Langlands.Global.RankinSelbergGlobal.equalSemilocalEquation :
    EqualSemilocalEquationStatement.{u, uQ}
```

proves `Langlands.Global.RankinSelbergGlobal.EqualSemilocalEquationStatement` (module
`EqualSemilocalEquationStatement`) with both universe parameters free: `u` for the number
field and `uQ` for the spectral presentations. No hypothesis is added.

## The statement

The statement, whose complete text and conventions are on the
[page of the statement](EqualSemilocalEquationStatement.md), says the following. Let `F` be
a number field with compact adele quotient and `ψ` a nontrivial unitary additive character
of the adeles trivial on `F`. Let `n = r + 1`, and let `T`, `T'` be actual cuspidal
realizations of `GL_n` with contragredient realizations `Td`, `Td'` and spectral
presentations `P`, `P'` whose finite components are irreducible and admissible. Let `S` be a
finite set of finite places containing both exceptional sets, outside which `ψ_v` has
conductor `𝒪_v`, and fix archimedean additive components and archimedean parameters of `T`,
`T'`, `Td`, `Td'`, from which `L_∞`, `L∨_∞` and `ε_∞` are defined. Then there are vectors
`x`, `x'` spherical outside `S` and a Schwartz–Bruhat function `Φ` standard outside `S`, a
real `σ` and meromorphic functions `A`, `B` on `ℂ`, nonzero off a discrete set, equal for
`σ < Re s` to the partial integrals `Ψ_(S∪∞)(s; W, W', Φ)` and `Ψ_(S∪∞)(s; W̃, W̃', Φ̂)`
(`partialEqualWhittakerIntegral`) of the global Whittaker functions `W`, `W'` of `x`, `x'`
for `ψ`, `ψ⁻¹`. For all canonical finite components `ψ_v` of `ψ`, self-dual measures `ν_v`
and integral gamma factors `G_v` (`RankinSelberg.IsPadicSymmetricGammaFactor` for the
actual local components of `P`, `P'`) at the places `v ∈ S`, off a discrete set,
`L_∞(s) B(1 − s) = (∏_(v ∈ S) G_v(q_v^(−s))) ε_∞(s) L∨_∞(1 − s) A(s)`.

## Proof as implemented

The proof is a single term:

```lean
equalSemilocalReduction equalSemilocalFactorization
```

Both declarations are in the namespace `Langlands.Global.RankinSelbergGlobal`.

1. `equalSemilocalReduction` (module [`EqualSemilocalReduction`](EqualSemilocalReduction.md))
   proves `EqualSemilocalReductionStatement.{u, uQ}`, the implication
   `EqualSemilocalFactorizationStatement.{u, uQ} → EqualSemilocalEquationStatement.{u, uQ}`.
   It applies the premise to the canonical finite components of `ψ` and their self-dual
   measures, which gives `x`, `x'`, `Φ` and a factorization of both partial integrals into
   an archimedean part (`Z`, `Zd`) times the local JPSS integrals at the places of `S`, with
   the archimedean functional equation `L_∞(s) Zd(1 − s) = κ ε_∞(s) L∨_∞(1 − s) Z(s)` and
   the sign identity `κ ∏_(v ∈ S) ζ_v^r = 1`. It replaces the local integrals by their
   rational continuations in `q_v^(−s)` (equal-rank JPSS theory), which makes `A` and `B`
   meromorphic and nonzero off a discrete set. Given `ψ_v`, `ν_v`, `G`, it identifies them
   with the canonical components and self-dual measures by uniqueness, applies the local
   functional equation `Rd_v(q_v^(−(1−s))) = ζ_v^r G_v(q_v^(−s)) R_v(q_v^(−s))` of
   Cogdell's Theorem 3.2 at each `v ∈ S`, multiplies over `S` and cancels the signs with
   the sign identity. Section 5 of its Markdown describes the argument in detail.
2. `equalSemilocalFactorization : EqualSemilocalFactorizationStatement.{u, uQ}` (module
   [`EqualSemilocalFactorizationProof`](EqualSemilocalFactorizationProof.md)) proves the
   premise: the factorization of the equal-rank partial integrals over `S` and the infinite
   places, the archimedean functional equations at the real and complex places (Jacquet
   2009, Theorem 2.1) and the central sign coming from the triviality of the central
   character of `T'` on `F^×`. Its Markdown describes that proof.

The universe parameters are inferred from the expected type. The `lean_check` inspection of
`equalSemilocalEquation` reports the level parameters `u`, `uQ` and only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

## Declarations

- `equalSemilocalEquation : EqualSemilocalEquationStatement.{u, uQ}` (theorem).

## Provenance

J. W. Cogdell, *Analytic theory of L-functions for GL_n*, in J. Bernstein and S. Gelbart
(eds.), *An Introduction to the Langlands Program* (2004), registered as
`cogdell-2004-analytic-theory-gln` (PDF page = printed page + 3): the proof of Theorem 4.1,
printed pp.219–220 (PDF pp.222–223), in which the global integrals factor over `S` and the
infinite places, the local functional equations are applied at each of these places and the
factors `ω'_v(−1)^(n−1)` cancel in the product (written out for `m < n`; the equal-rank case
is "entirely analogous", p.220); the nonarchimedean local functional equation for `m = n`
with Schwartz–Bruhat functions, Theorem 3.2, printed p.214 (PDF p.217); and the
archimedean theory of Jacquet and Shalika, §3.2, printed pp.216–217 (PDF pp.219–220),
Theorems 3.5 and 3.6. The archimedean functional equations follow H. Jacquet, *Archimedean
Rankin–Selberg integrals* (2009), Theorem 2.1, registered as
`jacquet-2009-archimedean-rankin-selberg`. The route of the Lean proof is the composition of
the two Library results above; the pages of those modules describe their proofs.
