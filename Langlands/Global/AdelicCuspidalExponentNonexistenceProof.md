# Proof of the nonexistence lemma of Bernstein–Lapid §6.4

Module `Langlands.Global.AdelicCuspidalExponentNonexistenceProof`.

`Langlands.Global.cuspidalExponentNonexistence` proves
`Langlands.Global.CuspidalExponentNonexistenceStatement.{u}` (module
`Langlands.Global.AdelicCuspidalExponentNonexistenceStatement`) at an arbitrary universe `u`,
without hypotheses. The statement is the lemma of §6.4 of Bernstein–Lapid for automorphic
functions on `U_R(𝔸) M_R(F) \ G(𝔸)`: if every cuspidal exponent `(Q, μ)` of `f`, a nonzero
component of the supplied cuspidal projections and exponent decompositions along some `Q ⊆ R`,
has `R = Q ∪ {β}` for a simple root `β ∉ Q` and `⟨Re μ, β^∨⟩ < 0`, then `f = 0`.

## The proof

The proof is the single term

```lean
cuspidalExponentNonexistenceReduction
  cuspidalExponentBoundedness parabolicCuspidalVanishing constantTermAutomorphy
```

`cuspidalExponentNonexistenceReduction` (module
`Langlands.Global.AdelicCuspidalExponentNonexistenceReduction`) proves
`CuspidalExponentNonexistenceReductionStatement`, the implication

`CuspidalExponentBoundednessStatement → ParabolicCuspidalVanishingStatement →
ConstantTermAutomorphyStatement → CuspidalExponentNonexistenceStatement`

at universe `u`. The proof applies it to three theorems of the Library, each proving its
statement without hypotheses:

- `cuspidalExponentBoundedness` (module `Langlands.Global.AdelicCuspidalExponentBoundednessProof`)
  proves `CuspidalExponentBoundednessStatement`: under the hypotheses of the lemma, for every
  `Q ⊆ R` and `g ∈ G(𝔸)` the function `m ↦ C_Q f(m g)` is bounded on `M_R(𝔸)^1`. This is the
  first step of the source proof, which derives it from Mœglin–Waldspurger I.4.1.
- `parabolicCuspidalVanishing` (module `Langlands.Global.AdelicParabolicCuspidalVanishingProof`)
  proves `ParabolicCuspidalVanishingStatement`, the vanishing criterion (8.1): for a matrix
  representation of positive size, a continuous function of moderate growth on
  `U_R(𝔸) M_R(F) \ G(𝔸)` whose constant terms along all `Q ⊆ R` lie in the cuspidal
  annihilators vanishes.
- `constantTermAutomorphy` (module `Langlands.Global.AdelicConstantTermAutomorphyProof`)
  proves `ConstantTermAutomorphyStatement`: constant terms of automorphic functions on
  parabolic quotients are automorphic.

The reduction follows the source proof (Bernstein–Lapid, pp. 203–204). Call `Q ⊆ R` maximal
if `R = Q ∪ {β}` for a simple root `β ∉ Q`.

1. The exponent hypothesis kills every component along a non-maximal `Q ⊆ R`, so the cuspidal
   projection `φc Q` vanishes at every non-maximal index, including `Q = R`. For such `Q` the
   constant term `C_Q f` lies in the cuspidal annihilator along `Q`, since its cuspidal
   pairings are those of `φc Q`.
2. If the matrix representation has size zero, the adelic group `G(𝔸)` has a single point. The
   constant term along `R` is `f` itself, and its cuspidal projection `φc R` is zero; pairing
   with the constant cusp form `1` then gives `f = 0`.
3. Otherwise the size is positive. Let `Q` be maximal in `R` and `J ⊊ Q`. Then no index
   contained in `J`, `J` included, is maximal in `R` (a count of simple roots). By
   constant-term automorphy, `C_J f` is automorphic on its parabolic quotient. By transitivity
   of constant terms (`constantTerm_constantTerm_of_parabolicQuotient`), its constant terms
   along the indices contained in `J` are those of `f`, which lie in the cuspidal annihilators
   by step 1. The vanishing criterion gives `C_J f = 0`, as in the source's use of
   Proposition 6.2 for non-maximal proper parabolics.
4. Hence `C_Q f` is cuspidal along a maximal `Q`, so it is a cuspidal projection of itself.
   Then `C_Q f - φc Q` is a cuspidal projection of `0`, and it vanishes by the vanishing
   criterion (`eq_zero_of_isCuspidalProjection_zero`); thus `C_Q f = φc Q`. Its
   right translates are bounded on `M_R(𝔸)^1` by `cuspidalExponentBoundedness`. On a line in
   the split component, chosen through the projection of `β^∨`, it is a bounded exponential
   polynomial whose exponents have negative real part, hence zero. So `φc Q = 0` for maximal
   `Q` as well.
5. All cuspidal projections along the indices `Q ⊆ R` now vanish, so every `C_Q f` lies in the
   cuspidal annihilator along `Q`, and the vanishing criterion, applied in positive size, gives
   `f = 0`.

The module `Langlands.Global.AdelicCuspidalExponentNonexistenceReduction` and its Markdown page
give the details.

The theorem is stated without explicit universe annotations on the three supplied theorems;
Lean instantiates each at the universe `u` of the statement.

## Sources

- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, J. Amer.
  Math. Soc. 37 (2024), 187–234: §6.4, the lemma (statement p. 203, proof pp. 203–204), and
  (8.1), p. 221. The journal PDF of the publication folder registered as
  `bernstein-lapid-2024-meromorphic-continuation-eisenstein` has SHA-256
  `6acbe78adf3a7ddff4be0caa92b169f0e609d1245f674a71fbc6989d6aef9268`.
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge
  University Press (1995), I.4.1, p. 49, the growth estimate invoked by Bernstein–Lapid for the
  boundedness step (`moeglin-waldspurger-1995-spectral-decomposition`).
