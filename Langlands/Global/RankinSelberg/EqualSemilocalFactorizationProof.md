# Proof: the factorization and archimedean premise of the equal-rank semi-local functional equation

Module `Langlands.Global.RankinSelberg.EqualSemilocalFactorizationProof`. The theorem

```lean
theorem Langlands.Global.RankinSelbergGlobal.equalSemilocalFactorization :
    EqualSemilocalFactorizationStatement.{u, uQ}
```

proves the Library proposition
`Langlands.Global.RankinSelbergGlobal.EqualSemilocalFactorizationStatement` (module
[`EqualSemilocalReduction`](EqualSemilocalReduction.md); Section 3 of its Markdown gives the
exact conventions), with both universe parameters `u` (the number field) and `uQ` (the spectral
presentations) free and no hypotheses.

## The statement

`EqualSemilocalFactorizationStatement.{u, uQ}` takes the binders and hypotheses of
`EqualSemilocalEquationStatement`: a number field `F : Type u` with `AdeleQuotient F` compact, a
unitary additive character `ψ` of the adeles trivial on `F`, actual cuspidal
realizations `T`, `Td`, `T'`, `Td'` of `GL_(r+1)` with `Td`, `Td'` contragredient to `T`, `T'`,
spectral presentations `P`, `P'` with irreducible admissible finite components, a finite set `S`
of finite places containing both exceptional sets with `FiniteAdditiveSupport ψ S`, the
archimedean additive components `aR`, `aC` of `ψ`, the archimedean parameters of `T`, `T'`,
`Td`, `Td'`, and the factors `L_∞`, `L∨_∞`, `ε_∞` defined from them (`infiniteL`,
`dualInfiniteL`, `infiniteEpsilon`). It also takes a family `ψv` of canonical finite
components of `ψ` and a family `νv` of measures self-dual for them. It asserts that there are
`x`, `x'` spherical outside `S` and a Schwartz–Bruhat `Φ` standard outside `S` such that, with
`W`, `W'` their global Whittaker functions for `ψ`, `ψ⁻¹`, `Wdual = W̃`, `W'dual = W̃'` and
`Φhat = Φ̂`, there are `σ : ℝ`, `Z Zd : ℂ → ℂ`, `κ : ℂ` and local test data
`D v : EqualLocalTestData` at the places `v ∈ S` (for the actual local components of `P`, `P'`)
with:

1. `Z`, `Zd` meromorphic on `ℂ` and nonzero off a discrete set (`Filter.codiscrete ℂ`);
2. off a discrete set, `L_∞(s) Zd(1 − s) = κ ε_∞(s) L∨_∞(1 − s) Z(s)`;
3. for each `v ∈ S` and each `a : ℝ`, some `s` with `a < Re s` and `(D v).integral s ≠ 0`, and
   likewise for `(D v).dualIntegral`;
4. `κ ∏_(v ∈ S) ζ_v^r = 1` whenever each `ζ_v` is the scalar by which `−1` acts on the model of
   the second local component (`(D v).HasMinusOneScalar (ζ v)`);
5. for `σ < Re s`, `partialEqualWhittakerIntegral F S W W' Φ s = Z(s) ∏_(v ∈ S) (D v).integral s`
   and `partialEqualWhittakerIntegral F S Wdual W'dual Φhat s = Zd(s) ∏_(v ∈ S) (D v).dualIntegral s`.

## Proof as implemented

The proof is a single term:

```lean
equalSemilocalFactorizationReduction complexPlaceFunctionalEquation.2
  realPlaceFunctionalEquation.2 archimedeanFactorization.2 archimedeanCentralSign
```

All declarations below are in the namespace `Langlands.Global.RankinSelbergGlobal`.

1. `equalSemilocalFactorizationReduction` (module
   [`EqualSemilocalFactorizationReduction`](EqualSemilocalFactorizationReduction.md)) proves
   `EqualSemilocalFactorizationReductionStatement.{u, uQ}`, the implication

   ```lean
   ComplexEqualFunctionalEquationStatement.{u} → RealEqualFunctionalEquationStatement.{u} →
     EqualArchimedeanFactorizationStatement.{u, uQ} → ArchimedeanCentralSignStatement.{u, uQ} →
       EqualSemilocalFactorizationStatement.{u, uQ}
   ```

   It takes `x`, `x'`, `Φ`, the nonzero constant `c`, the archimedean data, `σ₂` and the local
   test data `D` from the factorization premise. It applies the real and complex functional
   equations at each infinite place and takes `σ` above `σ₂` and all the archimedean
   half-planes. Then `Z` (resp. `Zd`) is `c` times the product of the meromorphic continuations
   of the archimedean integrals (resp. of the dual integrals), and
   `κ = (∏_(v real) ω'_v(−1)^r) ∏_(w complex) ω'_w(−1)^r`. Clause 2 is the product of the
   local functional equations over the infinite places, and clause 4 is the `r`-th power of
   the central sign identity. Section 4 of its Markdown describes the argument in detail.
2. `complexPlaceFunctionalEquation : ComplexPlaceFunctionalEquationStatement.{u}` (module
   [`ComplexPlaceFunctionalEquationProof`](ComplexPlaceFunctionalEquationProof.md)). Its second
   conjunct is `ComplexEqualFunctionalEquationStatement.{u}`, the equal-rank archimedean
   functional equation at a complex place (Jacquet 2009, Theorem 2.1).
3. `realPlaceFunctionalEquation : RealPlaceFunctionalEquationStatement.{u}` (module
   [`RealPlaceFunctionalEquationProof`](RealPlaceFunctionalEquationProof.md)). Its second
   conjunct is `RealEqualFunctionalEquationStatement.{u}`, the same at a real place.
4. `archimedeanFactorization : ArchimedeanFactorizationStatement.{u, uQ}` (module
   [`ArchimedeanFactorizationProof`](ArchimedeanFactorizationProof.md)). Its second conjunct is
   `EqualArchimedeanFactorizationStatement.{u, uQ}`, the equal-rank factorization of the
   partial integrals over `S` and the infinite places, with nonvanishing archimedean and local
   integrals (Cogdell 2004, pp.219–220).
5. `archimedeanCentralSign : ArchimedeanCentralSignStatement.{u, uQ}` (module
   [`ArchimedeanCentralSignProof`](ArchimedeanCentralSignProof.md)): the identity
   `(∏_(v real) ω'_v(−1)) (∏_(w complex) ω'_w(−1)) ∏_(v ∈ S) ζ_v = 1`, which comes from the
   triviality of the central character of `T'` on `F^×` (Cogdell 2004, p.220).

The universe parameters are inferred: `u` from the number field and `uQ` from the spectral
presentations in the factorization and sign statements. The unequal-rank first conjuncts of
the three conjunctions are not used. The theorem uses only `propext`, `Classical.choice` and
`Quot.sound`.

## Declarations

- `equalSemilocalFactorization : EqualSemilocalFactorizationStatement.{u, uQ}` (theorem).

## Relation to the literature

J. W. Cogdell, *Analytic theory of L-functions for GL_n* (2004), registered as
`cogdell-2004-analytic-theory-gln` (PDF page = printed page + 3): the factorization of the
global integral in the proof of Theorem 4.1 (printed p.219; the equal-rank case is "entirely
analogous", p.220), the cancellation `∏_(v ∈ S ∪ ∞) ω'_v(−1) = ω'(−1) = 1` (p.220), and the
archimedean theory of Jacquet and Shalika (§3.2, printed pp.216–217, Theorems 3.5 and 3.6).
H. Jacquet, *Archimedean Rankin–Selberg integrals* (2009), registered as
`jacquet-2009-archimedean-rankin-selberg`, Theorem 2.1 (p.6): the convergence, meromorphic
continuation and local functional equation of the archimedean integrals. The proof route is the
Library's: this module only composes the reduction with the four proved theorems, whose own
Markdown pages relate their proofs to these sources.
