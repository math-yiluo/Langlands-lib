# Proof: the partial Rankin–Selberg functional equation of cuspidal pairs

Module `Langlands.Global.Factors.CuspidalPairPartialGammaEquationProof`. The theorem

```lean
theorem Langlands.Global.cuspidalPairPartialGammaEquation :
    CuspidalPairPartialGammaEquationStatement.{u, uQ}
```

proves `Langlands.Global.CuspidalPairPartialGammaEquationStatement` (module
[`CuspidalPairPartialGammaReduction`](CuspidalPairPartialGammaReduction.md)) with both
universe parameters free: `u` for the number field and `uQ` for the spectral presentations.
Its type is exactly the statement; no hypothesis is added.

## The statement

Let `F` be a number field with compact adele quotient and `ψ` a nontrivial unitary additive
character of the adeles trivial on `F`. Let `T`, `T'` be actual cuspidal realizations of
ranks `r + 1`, `t + 1` with contragredient realizations `Td`, `Td'`, and `P`, `P'`, `Pd`,
`Pd'` spectral presentations of them whose finite components are irreducible and admissible.
Let `S` be a finite set of finite places containing the four exceptional sets, outside
which `ψ_v` has conductor `𝒪_v`, and fix archimedean additive components of `ψ` and
archimedean parameter lists of `T`, `T'`, `Td`, `Td'`, from which the archimedean factors
`L_∞`, `L∨_∞` and `ε_∞` are defined. Then there are a real `σ` and functions `Λ`, `Λd`,
meromorphic on `ℂ`, such that

1. for `Re s > σ`, whenever the Euler product over `v ∉ S` of the unramified pair factors
   `partialEulerFactor P P' _ _ v s` converges to `p`, `Λ(s) = L_∞(s) p`, and likewise
   `Λd(s) = L∨_∞(s) pd` for `Pd`, `Pd'`;
2. for all canonical finite components `ψ_v` of `ψ`, self-dual measures `ν_v` and integral
   gamma factors `G_v` (`RankinSelberg.IsPadicSymmetricGammaFactor` for the actual local
   components of `P`, `P'`) at the places `v ∈ S`, off a discrete subset of `ℂ`,
   `Λ(s) = (∏_(v ∈ S) G_v(q_v^(−s))) ε_∞(s) Λd(1 − s)`.

## Proof as implemented

The proof is a single term: the reduction `cuspidalPairPartialGammaGlobalReduction` applied
to ten theorems of the global Rankin–Selberg theory.

```lean
cuspidalPairPartialGammaGlobalReduction UnequalAnalytic.unequalAnalyticStatement_proof
  unequalUnfoldingStatement_proof unequalEulerFactorization unequalDualEulerFactorization
  unequalSemilocalEquation
  EqualAnalytic.equalAnalyticStatement_proof equalUnfoldingStatement_proof
  equalEulerFactorization equalDualEulerFactorization equalSemilocalEquation
```

1. `Langlands.Global.cuspidalPairPartialGammaGlobalReduction` (module
   [`CuspidalPairPartialGammaGlobalReduction`](CuspidalPairPartialGammaGlobalReduction.md))
   proves `CuspidalPairPartialGammaGlobalReductionStatement.{u, uQ}`: ten statements of the
   namespace `Langlands.Global.RankinSelbergGlobal` together imply the target. From the
   analytic properties, the unfolding, the two Euler factorizations and the semi-local
   equation in each rank case, it obtains meromorphic global integrals `I`, `J` with
   `I(s) = J(1 − s)`, their factorizations `I = A · p`, `J = B · pd` on a right half-plane
   through meromorphic semi-local factors `A`, `B`, and the semi-local equation
   `L_∞(s) B(1 − s) = (∏_(v ∈ S) G_v(q_v^(−s))) ε_∞(s) L∨_∞(1 − s) A(s)`. It defines `Λ` as
   `L_∞` times the Euler product on the half-plane and as `L_∞ I / A` elsewhere (and `Λd`
   likewise), which gives the two conclusions. The case `t > r` is reduced to `t < r` by
   exchanging the two realizations, using the symmetry of the unramified factors and of the
   archimedean L- and ε-factors. Its Markdown describes the argument in detail.
2. The ten premises are theorems of the Library, all in the namespace
   `Langlands.Global.RankinSelbergGlobal`:

   | Premise | Theorem | Module |
   | --- | --- | --- |
   | `UnequalAnalyticStatement.{u}` | `UnequalAnalytic.unequalAnalyticStatement_proof` | [`UnequalAnalyticProof`](../RankinSelberg/UnequalAnalyticProof.md) |
   | `UnequalUnfoldingStatement.{u}` | `unequalUnfoldingStatement_proof` | [`UnequalUnfoldingProof`](../RankinSelberg/UnequalUnfoldingProof.md) |
   | `UnequalEulerFactorizationStatement.{u, uQ}` | `unequalEulerFactorization` | [`UnequalEulerFactorizationProof`](../RankinSelberg/UnequalEulerFactorizationProof.md) |
   | `UnequalDualEulerFactorizationStatement.{u, uQ}` | `unequalDualEulerFactorization` | [`UnequalDualEulerFactorizationProof`](../RankinSelberg/UnequalDualEulerFactorizationProof.md) |
   | `UnequalSemilocalEquationStatement.{u, uQ}` | `unequalSemilocalEquation` | [`UnequalSemilocalEquationProof`](../RankinSelberg/UnequalSemilocalEquationProof.md) |
   | `EqualAnalyticStatement.{u}` | `EqualAnalytic.equalAnalyticStatement_proof` | [`EqualAnalyticProof`](../RankinSelberg/EqualAnalyticProof.md) |
   | `EqualUnfoldingStatement.{u}` | `equalUnfoldingStatement_proof` | [`EqualUnfoldingProof`](../RankinSelberg/EqualUnfoldingProof.md) |
   | `EqualEulerFactorizationStatement.{u, uQ}` | `equalEulerFactorization` | [`EqualEulerFactorizationProof`](../RankinSelberg/EqualEulerFactorizationProof.md) |
   | `EqualDualEulerFactorizationStatement.{u, uQ}` | `equalDualEulerFactorization` | [`EqualDualEulerFactorizationProof`](../RankinSelberg/EqualDualEulerFactorizationProof.md) |
   | `EqualSemilocalEquationStatement.{u, uQ}` | `equalSemilocalEquation` | [`EqualSemilocalEquationProof`](../RankinSelberg/EqualSemilocalEquationProof.md) |

   The modules are in the directory `Langlands/Global/RankinSelberg`; their pages describe
   their proofs.

The universe parameters are inferred from the expected type. The `lean_check` inspection of
`cuspidalPairPartialGammaEquation` reports the level parameters `u`, `uQ` and only the
axioms `propext`, `Classical.choice` and `Quot.sound`.

## Declarations

- `Langlands.Global.cuspidalPairPartialGammaEquation :
  CuspidalPairPartialGammaEquationStatement.{u, uQ}` (theorem).

## Provenance

J. W. Cogdell, *Analytic theory of L-functions for GL_n*, in J. Bernstein and S. Gelbart
(eds.), *An Introduction to the Langlands Program* (2004), registered as
`cogdell-2004-analytic-theory-gln` (PDF page = printed page + 3): the proof of Theorem 4.1,
printed pp.219–220 (PDF pp.222–223), which combines the global functional equation of the
Rankin–Selberg integrals (Theorems 2.1 and 2.2, printed pp.207 and 211), their Euler
factorization by unfolding and the unramified computation (§2.2 and Theorem 3.3), and the
local functional equations at the places of `S` (Theorem 3.2, printed p.214) and at the
archimedean places (§3.2, printed pp.216–217). The gamma factors at the places of `S` are
those of H. Jacquet, I. I. Piatetski-Shapiro and J. A. Shalika, *Rankin–Selberg
convolutions* (1983), registered as `jpss-1983-rankin-selberg`, Theorem 2.7 and (2.12). The
route of the Lean proof is the composition of the Library results above.
