# Power-trace independence for finite families of Hecke characters

The module `Langlands.Automorphic.Unramified.HeckePowerTraceIndependenceProof` proves the
proposition `Langlands.Automorphic.Unramified.HeckePowerTraceIndependenceStatement.{u}`
(module `Langlands.Automorphic.Unramified.HeckeCharacterRigidityStatement`) as the theorem
`Langlands.Automorphic.Unramified.heckePowerTraceIndependence`, at an arbitrary universe
`u`.

## The statement

Let `K` be a number field and `χ : Fin r → HeckeCharacter K` an injective family of Hecke
characters. Let `S` be a finite set of finite places outside which every `χ i` is
unramified. Let `c : Fin r → ℂ` be such that

`∑_i c_i χ_{i,v}(π)^k = 0`

for every finite place `v ∉ S`, every unit `π` of the completion `K_v` of valuation
`exp (-1)` (a uniformizer), and every `k > 0`. Then every `c_i` is `0`. This is the rank-one
case of the linear independence of the power traces of distinct cuspidal representations
(Jacquet–Shalika 1981, Theorem 4.2).

## Proof

The Library proves that independence for distinct positive-rank cuspidal classes, as the
first conjunct (`CuspidalPowerTraceIndependenceStatement`) of `cuspidalSpectralRigidity`.
The proof applies it to the rank-one classes of the characters.

- `RankOneHecke.cuspidalClass (χ i)` is the cuspidal class of the `GL(1)` realization of
  `χ i`. `RankOneHecke.cuspidalSystem (χ i)` is its unramified spectral system, and
  `RankOneHecke.cuspidalClass_hasSpectralSystem` attaches the system to the class. The
  family of classes is injective because `χ` is injective and
  `RankOneHecke.cuspidalClass_injective` holds. That lemma is in the module
  `Langlands.Automorphic.Unramified.HeckeEulerProductRigidityProof`.
- `RankOneHecke.cuspidalSystem_powerTrace` (this module): outside the exceptional set of
  `cuspidalSystem χ`, the `k`-th power trace at `v` is `χ_v(ϖ_v)^k`. Here `ϖ_v` is the
  uniformizer `uniformizerUnit` of the canonical `p`-adic package `padicField v`. The proof
  compares the Euler polynomial of the system with that of the one-element tuple
  `χ_v(ϖ_v)` (`cuspidalSystem_eulerPolynomial`, `Eigenvalues.eulerPolynomial_ofTuple`).
  Equal Euler polynomials give equal power traces
  (`CuspidalSpectralRigidityReduction.powerTrace_eq_of_eulerPolynomial_eq`).
- The finite set used is `S` together with the exceptional sets of the systems
  `cuspidalSystem (χ i)`. At a place `v` outside it, the hypothesis is applied to the
  uniformizer `ϖ_v`. Its valuation is `exp (-1)` by
  `CompletionPadic.valued_uniformizerUnit_padicFieldAt`. This gives the vanishing of
  `∑_i c_i · powerTrace v k`, and the general theorem gives `c_i = 0`.

The compactness of the adele quotient, which the general theorem takes as an instance, is
supplied by `compactSpace_adeleQuotient`.
