# The cyclic cuspidal fibre from power-trace recovery: proof

`Langlands.Automorphic.Unramified.cyclicCuspidalFiber` proves
[`CyclicCuspidalFiberStatement`](CyclicCuspidalFiberStatement.md) at all four
of its universes: `uF` and `uE` for the number fields `F` and `E`, and `uS`
and `uT` for the local-factor carriers of the two supplied attachments. The
data are a cyclic Galois extension `E/F` of degree `n = [E : F]`, two full
cuspidal classes `c` and `d` of rank `r + 1` over `F`, and spectral systems
`s` and `t` attached to `c` and `d`. The hypothesis is that their
residue-degree powers agree at almost every place
(`SpectralSystem.SameResidueDegreePowers E s t`). The proof produces a Hecke
character `χ` of `F` that is trivial on idele-class norms from `E` and
satisfies `IsoClass.IsFiniteOrderDeterminantTwist χ c d`.

The proof twists `c` and `d` by every power of a character `η` whose kernel
is the norm group. It shows that the two families of twists have the same
power-trace sums at almost every place. Power-trace constituent recovery
then matches the families term by term, and the twist relation is read off
from the term with index `0`.

## Inputs from the Library

- `cuspidalSpectralRigidity` proves `CuspidalSpectralRigidityStatement`; the
  proof uses its second component,
  `CuspidalPowerTraceConstituentRecoveryStatement`. Let `C` and `D` be two
  finite families of positive-rank cuspidal classes, with attached spectral
  systems. Suppose the direct sums of these systems
  (`SpectralSystem.finiteSum`) have the same `k`-th power traces for every
  `k > 0` at almost every place (`SamePowerTraces`). Then there is a
  bijection `e` of the index sets with `C i = D (e i)` for all `i`. All
  attachments in this statement use one local-factor universe.
- `HeckeCharacter.cyclicNormKernelCharacter` proves
  `CyclicNormKernelCharacterStatement`. In particular it supplies a Hecke
  character `η` of `F` with `η.HasNormKernel E`: `η x = 1` exactly when `x`
  is an idele-class norm from `E`.
- `HeckeCharacter.cyclicNormKernelUnramifiedOrder` proves
  `CyclicNormKernelUnramifiedOrderStatement`. For such an `η` and almost
  every finite place `v`, each place `w` of `E` above `v` has ramification
  index `1`, and the value `ζ_v = η.finiteUniformizerValue v` of `η_v` at
  the uniformizer of `F_v` has multiplicative order equal to the residue
  degree `f_w`.
- `IsoClass.HasSpectralSystem.determinantTwist`: if `s` is attached to `c`
  and `χ` has finite order, then the twisted class
  `c.determinantTwist χ hχ` has an attached system. This system is `s`
  scaled at each place `v` by `χ.finiteUniformizerValue v`
  (`SpectralSystem.scale`), restricted to the complement of
  `s.exceptional ∪ χ.finiteDeterminantTail (r + 1) hχ`.

## Step 1: a common local-factor universe

The recovery statement attaches both families with the same local-factor
universe, while the attachments of `c` and `d` have independent universes
`uS` and `uT`. `CuspidalSpectralPresentation.universeLift` raises the local
factors of a presentation to `max uS uT`. It keeps the realization and the
spectral system, so `s` and `t` are attached to `c` and `d` at the common
universe `max uS uT`.

## Step 2: the norm-kernel character and its powers

Take `η` with `η.HasNormKernel E`. Every power `η ^ i` is trivial on norms
from `E`, since `(η ^ i) x = (η x) ^ i`. Hence `η ^ i` has finite order
(`IsTrivialOnNorm.hasFiniteOrder`), and `η ^ n = 1`
(`IsTrivialOnNorm.pow_finrank_eq_one`).

For `i : Fin n`, let `C i` be the positive-rank class of
`c.determinantTwist (η ^ i)`, and let `D i` be that of
`d.determinantTwist (η ^ i)` (`PositiveRankCuspidalClass.ofFixedRank`). By
`IsoClass.HasSpectralSystem.determinantTwist`, the scaled and restricted
systems `sC i` and `tD i` built from `s` and `t` are attached to `C i` and
`D i` at the universe `max uS uT`.

## Step 3: equal power-trace sums

By `SpectralSystem.finiteSum_samePowerTraces_iff`, it suffices to show that
for almost every finite place `v` and every `k > 0`,
`∑_{i < n} p_k(sC i, v) = ∑_{i < n} p_k(tD i, v)`, where `p_k` is the `k`-th
power trace of the unordered eigenvalue multiset. Take `v` in the cofinite
set where the residue-degree hypothesis holds and where the conclusion of
`cyclicNormKernelUnramifiedOrder` holds. Let `w = placeAbove E v` be the
chosen place of `E` above `v`, `f = f_w`, and `ζ = ζ_v`.

- The value of `η ^ i` at the uniformizer is `ζ ^ i`, since Hecke
  characters are multiplied pointwise. With `η ^ n = 1` this gives
  `ζ ^ n = 1`. The order of `ζ` is `f`.
- `SpectralSystem.scale_powerTrace` gives
  `p_k(sC i, v) = (ζ ^ i) ^ k · p_k(s_v)` and
  `p_k(tD i, v) = (ζ ^ i) ^ k · p_k(t_v)`.
- The hypothesis at `w` gives `s_v ^ f = t_v ^ f` as eigenvalue multisets
  (`Eigenvalues.power`).

The private lemma `sum_twistedPowerTrace_eq` proves the orthogonality
identity: `∑_{i < n} (ζ ^ i) ^ k · p_k(a) = ∑_{i < n} (ζ ^ i) ^ k · p_k(b)`
whenever `ζ ^ n = 1`, `ζ` has order `f`, and `a ^ f = b ^ f`. Factor out
the common sum `∑_{i < n} (ζ ^ i) ^ k`.

- If `ζ ^ k = 1`, then `f` divides `k`. Write `k = f j`. Then
  `Eigenvalues.powerTrace_power` gives
  `p_k(a) = p_j(a ^ f) = p_j(b ^ f) = p_k(b)`.
- Otherwise `x = ζ ^ k` satisfies `x ≠ 1` and `x ^ n = 1`. The geometric sum
  `∑_{i < n} x ^ i = (x ^ n - 1) / (x - 1)` is `0`, so both sides vanish.

So the direct sums `finiteSum sC` and `finiteSum tD` have the same power
traces at almost every place.

## Step 4: recovery and the twist relation

Constituent recovery at the universe `max uS uT`, with both index sets
`Fin n`, gives a bijection `e` with `C i = D (e i)` for every `i`. Since
`n > 0` (`Module.finrank_pos`), take `i = 0` and `j = e 0`.
`PositiveRankCuspidalClass.ofFixedRank_injective` gives
`c.determinantTwist (η ^ 0) = d.determinantTwist (η ^ j)` as classes of rank
`r + 1`.

`IsoClass.isFiniteOrderDeterminantTwist_determinantTwist` gives the twist
relation from `c` to `c.determinantTwist (η ^ 0)` by `η ^ 0`. It also gives
the relation from `d` to `d.determinantTwist (η ^ j)` by `η ^ j`. The equality
above identifies the two targets. Composing the first relation with the
inverse of the second (`IsoClass.IsFiniteOrderDeterminantTwist.trans` and
`.symm`) gives `IsFiniteOrderDeterminantTwist χ c d` with
`χ = η ^ 0 · (η ^ j)⁻¹`. This character is trivial on norms from `E`,
because both `η ^ 0` and `η ^ j` are.

The proof uses no unitarity hypothesis and no L-function. Its only analytic
input is the recovery statement.

## Source and comparison with the original proof

The theorem is Arthur–Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula* (1989), Chapter III, Theorem 3.1,
printed p.201 (one-based PDF p.215), registered as
`arthur-clozel-1989-base-change`. That proof first reduces to unitary
representations. It then compares the partial L-function
`∏_i L^S(s, π ⊗ π̃' ⊗ η^i)` with `∏_i L^S(s, π ⊗ π̃ ⊗ η^i)`. The local
factors agree because `η_v(ϖ_v)` has order equal to the residue degree at
unramified places. The pole at `s = 1` and nonvanishing on `Re s = 1` then
give `π' ≅ π ⊗ η^i` for some `i`.

The Lean proof uses the same local identity in power-trace form (Step 3).
In place of the pole and nonvanishing argument it uses numerical constituent
recovery, the Jacquet–Shalika step (Jacquet and Shalika 1981, Theorem 4.4)
that the Library states as `CuspidalPowerTraceConstituentRecoveryStatement`.
Recovery applies to finite families of cuspidal classes and needs no
unitarity, so the proof has no unitary reduction.
