# Raynaud's criterion for semiabelian reduction

Module `Langlands.AbelianScheme.RaynaudSemiabelianCriterionProof`. The
theorem `Langlands.AbelianScheme.raynaudSemiabelianCriterion` proves
`Langlands.AbelianScheme.RaynaudSemiabelianCriterionStatement` in every
universe `u`: let `V` be a discrete valuation ring with fraction field `K`,
`B` an abelian variety over `K` with a Néron model `N` over `V`, and `n ≥ 3`
an integer that is a unit of `V`. If all `n`-torsion points of `B` over an
algebraic closure of `K` are rational (`HasRationalGeometricTorsion B n`),
then `N` has semiabelian geometric special identity component
(`N.HasGeometricSemiabelianReduction`). The exact quantifiers are those of
`Langlands/AbelianScheme/RaynaudSemiabelianCriterionStatement.lean`.

## Implemented proof

The proof is one application of `raynaudSemiabelianCriterionReduction`
(`Langlands/AbelianScheme/RaynaudSemiabelianCriterionReduction.lean`), which
proves the implication

```text
UnipotentInertiaSemiabelianReductionStatement.{u} →
  AbelianInertiaQuasiUnipotentStatement.{u} →
    RaynaudSemiabelianCriterionStatement.{u}
```

to two theorems, in this order:

- `unipotentInertiaSemiabelianReduction`
  ([UnipotentInertiaSemiabelianReductionProof.md](UnipotentInertiaSemiabelianReductionProof.md)):
  Grothendieck's Galois criterion, from unipotent inertia to semiabelian
  reduction, over a discrete valuation ring;
- `abelianInertiaQuasiUnipotent`
  (`Langlands/AbelianScheme/AbelianInertiaQuasiUnipotentProof.lean`):
  Grothendieck's monodromy theorem, over a Henselian discrete valuation ring
  with separably closed residue field every element of the fundamental group
  of the generic point has a positive power acting unipotently on the
  rational `ℓ`-adic Tate module of an abelian variety.

The reduction chooses a prime power `ℓ ^ a ≥ 3` dividing `n`. At each test
ring of the Galois criterion, an element `g` of the fundamental group has a
power `g ^ m` acting unipotently, by the monodromy theorem. Since the
`n`-torsion is rational, `g - 1` is divisible by `ℓ ^ a` on the integral
Tate module; a congruent quasi-unipotent endomorphism is unipotent, so `g`
acts unipotently, and the Galois criterion gives semiabelian reduction.

## Relation to the sources

Silverberg and Zarhin, *Semistable reduction and torsion subgroups of
abelian varieties*, Ann. Inst. Fourier 45 (1995), registered as
`silverberg-zarhin-1995-semistable-reduction-torsion`, §3, Theorem 3.5
(printed p. 406), state Raynaud's criterion and refer for the proof to
Grothendieck, SGA 7 I, Exposé IX (Lecture Notes in Mathematics 288, 1972,
pp. 313–523), Proposition 4.7, cited by item number since the registered
transcription `grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`
has no printed pagination. SGA 7 IX obtains 4.7 from the semistable
reduction theorem 3.6; the reduction applied here uses instead the monodromy
theorem and the Galois criterion of SGA 7 IX, Corollaire 3.8, as explained
in `Langlands/AbelianScheme/RaynaudSemiabelianCriterionReduction.md`.
Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §7.4 (printed
p. 181), define semi-abelian reduction by the condition on the identity
component of the special fibre of the Néron model that the conclusion
expresses over the algebraic closure of the residue field.
