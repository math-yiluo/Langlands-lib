# Proof: the semi-local functional equation of the unequal-rank partial Whittaker integrals

Module `Langlands.Global.RankinSelberg.UnequalSemilocalEquationProof`. The theorem

```lean
theorem Langlands.Global.RankinSelbergGlobal.unequalSemilocalEquation :
    UnequalSemilocalEquationStatement.{u, uQ}
```

proves `Langlands.Global.RankinSelbergGlobal.UnequalSemilocalEquationStatement` (module
`UnequalSemilocalEquationStatement`) with both universe parameters free: `u` for the number
field and `uQ` for the spectral presentations. No hypothesis is added.

The statement, whose complete text and conventions are on the
[page of the statement](UnequalSemilocalEquationStatement.md), says the following. Let `F`
be a number field with compact adele quotient and `ψ` a nontrivial unitary additive
character of the adeles trivial on `F`. Let `t < r`, and let `T`, `T'` be actual cuspidal
realizations of `GL_(r+1)` and `GL_(t+1)` with contragredient realizations `Td`, `Td'` and
spectral presentations `P`, `P'` whose finite components are irreducible and admissible.
Let `S` be a finite set of finite places containing both exceptional sets, outside which
`ψ_v` has conductor `𝒪_v`, and fix archimedean additive components and archimedean
parameters. Then there are vectors `x`, `x'` spherical outside `S`, a real `σ` and
meromorphic functions `A`, `B` on `ℂ`, nonzero off a discrete set, equal for `σ < Re s` to
the partial integrals `Ψ_(S∪∞)(s; W, W')` and `Ψ̃_(S∪∞)(s; ρ(w_(n,m)) W̃, W̃')` of the
global Whittaker functions of `x`, `x'`. For all canonical finite components `ψ_v`,
self-dual measures `ν_v` and integral gamma factors `G_v`
(`RankinSelberg.IsPadicSymmetricGammaFactor`) at the places `v ∈ S`, off a discrete set,
`L_∞(s) B(1 − s) = (∏_(v ∈ S) G_v(q_v^(−s))) ε_∞(s) L∨_∞(1 − s) A(s)`.

## Proof as implemented

The proof consists of two terms.

1. `archimedeanSemilocalTheory : ArchimedeanSemilocalTheoryStatement.{u, uQ}`.
   `ArchimedeanSemilocalTheoryStatement` (module `ArchimedeanSemilocalTheoryStatement`) is
   the conjunction
   `ArchimedeanFunctionalEquationStatement.{u} ∧ ArchimedeanFactorizationStatement.{u, uQ} ∧
   ArchimedeanCentralSignStatement.{u, uQ}`, and
   `ArchimedeanFunctionalEquationStatement.{u}` is in turn the conjunction
   `ComplexPlaceFunctionalEquationStatement.{u} ∧ RealPlaceFunctionalEquationStatement.{u}`
   (module `ArchimedeanFunctionalEquationStatement`). The proof is the anonymous constructor
   applied to four Library theorems:
   * `complexPlaceFunctionalEquation` (module `ComplexPlaceFunctionalEquationProof`): the
     archimedean local functional equations at the complex places, in unequal and in equal
     ranks;
   * `realPlaceFunctionalEquation` (module `RealPlaceFunctionalEquationProof`): the same at
     the real places;
   * `archimedeanFactorization` (module `ArchimedeanFactorizationProof`): the factorization
     of the partial integrals into a product of local integrals at the places of `S` and at
     the infinite places, in both rank ranges;
   * `archimedeanCentralSign` (module `ArchimedeanCentralSignProof`): the central sign, the
     identity `(∏_(v real) ω'_v(−1)) · (∏_(w complex) ω'_w(−1)) · ∏_(v ∈ S) ζ_v = 1` for the
     scalars `ζ_v` by which `−1` acts on Whittaker functionals of the local components of
     `P'` at `v ∈ S`; it gives the cancellation of the signs `ω'_v(−1)^(n−1)` over `S` and
     the infinite places.
2. `unequalSemilocalEquation : UnequalSemilocalEquationStatement.{u, uQ}`. The Library
   theorem `unequalSemilocalArchimedeanReduction` (module
   `UnequalSemilocalArchimedeanReduction`) proves
   `UnequalSemilocalArchimedeanReductionStatement.{u, uQ}`, the implication
   `ArchimedeanSemilocalTheoryStatement.{u, uQ} → UnequalSemilocalEquationStatement.{u, uQ}`.
   It derives the premise `UnequalSemilocalFactorizationStatement` from the archimedean
   semi-local theory (`unequalSemilocalFactorization_of_archimedean`) and then applies
   `unequalSemilocalEquation_of_factorization`, which uses the local functional equations
   at the finite places of `S` through the gamma factors `G_v`. The theorem is this
   reduction applied to `archimedeanSemilocalTheory`.

The `lean_check` inspection of `unequalSemilocalEquation` reports the level parameters `u`,
`uQ` and only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Declarations

- `archimedeanSemilocalTheory : ArchimedeanSemilocalTheoryStatement.{u, uQ}` (theorem).
- `unequalSemilocalEquation : UnequalSemilocalEquationStatement.{u, uQ}` (theorem).

## Provenance

J. W. Cogdell, *Analytic theory of L-functions for GL_n*, in J. Bernstein and S. Gelbart
(eds.), *An Introduction to the Langlands Program* (2004), registered as
`cogdell-2004-analytic-theory-gln` (PDF page = printed page + 3): the proof of Theorem 4.1,
printed pp.219–220 (PDF pp.222–223), in which the global integrals factor over `S` and the
infinite places, the local functional equations are applied at each of these places and the
factors `ω'_v(−1)^(n−1)` cancel in the product; the nonarchimedean local functional
equation, Theorem 3.2, printed p.214 (PDF p.217); and the archimedean theory of Jacquet and
Shalika, §3.2, printed pp.216–217 (PDF pp.219–220), Theorems 3.5 and 3.6. The archimedean
functional equations follow H. Jacquet, *Archimedean Rankin–Selberg integrals* (2009),
Theorem 2.1, registered as `jacquet-2009-archimedean-rankin-selberg`. The route of the Lean
proof is the composition of the Library results listed above; the pages of those modules
describe their proofs.
