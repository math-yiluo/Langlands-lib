# The equality of the twisting exponents in the descent step of Proposition 4.8

Module `Langlands.Global.Arithmetic.HarrisProposition48DescentPairPoleProof`. It proves
`Langlands.Global.Harris.Proposition48DescentPairPoleStatement` (module
`Langlands.Global.Arithmetic.HarrisProposition48DescentMultiplicityReduction`) as
`Langlands.Global.Harris.proposition48DescentPairPole`, with the universe parameters `uF`, `uV`
of the statement. Only the standard axioms are used.

## Statement

In the setting of the descent step of Harris's Proposition 4.8 with multiplicity (Henniart 2001,
§5.10): `D/E` cyclic of prime degree `p` with a single Mackey class, a conjugate self-dual,
Galois-stable cuspidal Mackey constituent `S` over `D`, `η` with norm kernel `D`, a cuspidal
`S₀` over `E` of which `S` is a weak base change, and `T₀ = S₀ ⊗ (ψ ∘ det)` conjugate self-dual.
Suppose that at almost every finite place the `a`-th power of the Euler polynomial of a spectral
system `s` of `T₀` is the product over `k` of the Euler polynomials of spectral systems `t k`
weakly induced from `ξ · ((ψ η^{i k}) ∘ N_{E'/E})`, with `i k < p`. Then all exponents `i k`
are equal.

## The proof

The statement follows by applying `proposition48DescentPairPoleReduction` (module
`HarrisProposition48DescentPairPoleReduction`), which proves
`Proposition48DescentPairPoleReductionStatement.{uF, uV}`, to the three limits of pair
logarithmic series stated in `Langlands.Global.Factors.SpectralPairLogLimitStatement`, at the
universe levels the reduction requires:

1. `cuspidalSelfPairLogLimit.{0, uV}` (module `CuspidalSelfPairLogLimitProof`) proves
   `CuspidalSelfPairLogLimitStatement.{0, uV}`: the normalized self-pair series of a spectral
   system attached to a cuspidal class tends to `1` at `s = 1` (Jacquet–Shalika II, (4.1)).
2. `cyclicBaseChangeTwistSumPairLogLimit.{0, 0, uV, uV}` (module
   `CyclicBaseChangeTwistSumPairLogLimitProof`) proves
   `CyclicBaseChangeTwistSumPairLogLimitStatement.{0, 0, uV, uV}`: under a cyclic base change
   of prime degree `p`, the sum over `0 ≤ e < p` of the normalized self-pair series twisted by
   `η^e` tends to `1` (Arthur–Clozel III, Lemma 4.3, in logarithmic form).
3. `WeakInductionPairLog.weakInductionTwistedPairLogLimit.{0, 0}` (module
   `WeakInductionPairLogLimitProof`) proves `WeakInductionTwistedPairLogLimitStatement.{0, 0}`:
   the normalized twisted self-pair series of a weakly induced spectral system tends to a natural
   number.

The argument of the reduction is described in `HarrisProposition48DescentPairPoleReduction.md`:
place by place the twisted self-pair series of `s` is compared with that of one `t k`, and the
three limits force the count of pairs `(j₁, j₂)` with `i j₁ ≠ i j₂` to be zero.

## Sources

- G. Henniart, *Sur la conjecture de Langlands locale pour `GL_n`*, J. Théor. Nombres Bordeaux
  13 (2001), §5.10, printed p. 181: from `(*)` the L-function `L(Σ_T ⊗ Σ_T^∨, s)` has a pole of
  order `a²`, which is possible only if all `χ_i` are equal. Registered
  `henniart-2001-langlands-locale-gln-jtnb`, SHA-256
  `c9db009ee2f2e561d834b9e1ef07a8b27ff40d0edd19546d3351f38f39b2dac5`.
- The sources of the three limits are given in the Markdown pages of the modules
  `CuspidalSelfPairLogLimitProof`, `CyclicBaseChangeTwistSumPairLogLimitProof` and
  `WeakInductionPairLogLimitProof`.
