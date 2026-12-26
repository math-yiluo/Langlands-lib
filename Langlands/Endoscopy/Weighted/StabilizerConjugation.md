# Orbital integrals of a group action at conjugate points

The module `Langlands.Endoscopy.Weighted.StabilizerConjugation` compares the
orbital integrals of a group action at two points of one orbit. Throughout `G`
is a topological group acting on a set `L`, `a : L` and `x : G`, and the
declarations live in the namespace
`Langlands.Endoscopy.Weighted.StabilizerConjugation`. This is the elementary
fact that an orbital integral depends only on the orbit once the stabilizer
and quotient measures are transported along with the point; the module
proves it for the measures that enter the positive sums of
`Langlands.Endoscopy.Nonstandard.UnitRealizationSteps`.

## Transport of stabilizers and quotients

- `mem_stabilizer_conj_iff`: `x⁻¹ h x` fixes `x⁻¹ • a` exactly when `h`
  fixes `a`.
- `stabilizerConj a x`: conjugation by `x⁻¹`, as an isomorphism of
  topological groups from the stabilizer of `a` to that of `x⁻¹ • a`.
- For `H = Stab(a)` and `J = Stab(x⁻¹ • a) = x⁻¹ H x`, `orbitQuotientConj a x`
  is the homeomorphism `H \ G → J \ G` that sends `Hc` to `J(x⁻¹c)`.
  Indeed, `d c⁻¹ ∈ H` holds exactly when `(x⁻¹d)(x⁻¹c)⁻¹ ∈ J`.
- `orbitFunction_conj`: the orbit function of `f : L → ℂ` at `x⁻¹ • a`
  evaluated at the translated coset equals the orbit function at `a`.
- `stabilizerConj_preimage_positive`: for every `p : ℕ`, conjugation carries
  the set of `t` with `t ^ (p ^ n) → 1` onto the same set in the other
  stabilizer, since conjugation is a continuous group isomorphism.

## Measures

- `quotientAverage_conj`: if the stabilizer measure at `x⁻¹ • a` is the
  image of the one at `a` under `stabilizerConj`, the quotient average at the
  translated coset equals the quotient average of the translated function.
- `isCompatible_map_conj`: for a left-invariant measure `μ` on `G`, the image
  measures under `stabilizerConj` and `orbitQuotientConj` again satisfy the
  Weil formula `IsCompatible` (by left invariance of `μ` under
  `c ↦ x⁻¹ c`).
- `orbitalIntegral_map_conj`: the orbital integral at `x⁻¹ • a` for the image
  of the quotient measure equals the orbital integral at `a`.
- `isMulRightInvariant_map_conj`: the image of a right-invariant stabilizer
  measure is right invariant.

## Independence of the point

`positive_orbital_conj` assumes `G` locally compact and second countable, the
stabilizer of `x⁻¹ • a` closed, a left-invariant measure `μ` on `G`, and at
each of the two points a right-invariant stabilizer measure, finite on
compacts and positive on open sets, together with a quotient measure
compatible with it and `μ`. Then for every `p : ℕ` and every `f`, the product

  (mass of `{t | t ^ (p ^ n) → 1}` as a nonnegative real) × (orbital integral of `f`)

is the same at `a` and at `x⁻¹ • a`.

Proof: transport the stabilizer measure `dt` at `a` to `dtm` at
`x⁻¹ • a`. It is right invariant, finite on compacts and positive on open
sets, so `dt' = c • dtm` for some `c > 0`
(`exists_eq_smul_of_isMulRightInvariant`). The transported quotient measure is
compatible with `dtm` (`isCompatible_map_conj`), so by uniqueness of
compatible quotient measures (`IsCompatible.smul_eq_smul`) the given quotient
measure at `x⁻¹ • a` times `c` is the transported one. Thus
`c · O(x⁻¹ • a) = O(a)` by `orbitalIntegral_map_conj`. The positive set has
the same `dtm`- and `dt`-mass by `stabilizerConj_preimage_positive`, so its
`dt'`-mass is `c` times its `dt`-mass, and the two products agree.
