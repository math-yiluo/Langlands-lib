# Proof of the assembly of the source Plancherel theorems

`rationalSourcePlancherelReduction` proves
`RationalSourcePlancherelReductionStatement`: the continuity of the
wave-packet map of Proposition VI.3.1
(`RationalSourceComponentContinuityStatement`) and the inverse identity of
Théorème VII.2.5 (`RationalSourceSynthesisInverseStatement`) give the eight
conjuncts of `RationalSourcePlancherelStatement`. All names below are in the
namespace `Langlands.HarishChandraSchwartz`.

## The two bundles of inputs

The proof first completes the two premises to the hypotheses of the
reductions it applies.

- `RationalSourceSynthesisInputsStatement` is the conjunction of the
  component continuity, the proper packet integrability of Lemme VI.2.2, the
  inverse identity and the proper orbit symmetry of Remarque VIII.2.2. The
  first and third are the premises; the second and fourth are
  `rationalSourceProperPacketIntegrability` and
  `rationalSourceProperOrbitSymmetry`.
- `RationalSourceAssociationTransportStatement` is the conjunction of the
  three one-orbit transports of Remarque VII.2.4, proved by
  `rationalSourceCoefficientTransport`, `rationalSourceDensityTransport`
  and `rationalSourcePairingTransport`.

## The eight conjuncts

1. *Isometry (VII.2.5).* `rationalSourceSynthesisIsometryReduction` derives
   `RationalSourceSynthesisIsometryStatement` from the inverse identity alone.
2. *Inverse (VII.2.5).* This conjunct is the second premise.
3. *Surjectivity (VIII.1.1).* `rationalSourceSynthesisSurjectivityReduction`
   applies to the synthesis inputs.
4. *Character inversion (VIII.1 (3)).*
   `rationalSourceCharacterInversionReduction` applies to the synthesis
   inputs and the association transports.
5. *Fixed-coefficient finiteness.* The private theorem
   `fixedCoefficientFiniteness_of_sourceSynthesis` composes three steps.
   - `rationalSourceSynthesisReduction` applied to the synthesis inputs gives,
     as its second component, `RationalSourceDegreeZeroOperatorExistenceStatement`:
     a degree-zero operator at every special-vertex compact and every closed
     height integral on it. The operator is obtained from the conclusions of
     the induction on the relative semisimple rank, orbit finiteness and
     source-normalized Fourier injectivity at the ranks below that of the
     group.
   - `rationalSourceDegreeZeroCentralFiniteReduction` turns the operators
     into `RationalCuspidalCentralProjectionFiniteStatement`, the form of
     Proposition VIII.4.1 for the raw central level image, at every Iwasawa
     compact and every closed matrix height. Its proof applies the operator
     at a special packet compact `L` and at a conjugate of the height that is
     integral on `L`, and carries the finiteness back to the given compact and
     height.
   - `rationalCuspidalCompactIwasawaFinitenessReduction` combines this with
     the existence of a compact open Iwasawa subgroup
     (`rationalIwasawaCompactExistence`) and the same-level lift of
     bi-invariant discrete-series coefficients
     (`rationalCuspidalFixedCoefficientLifting`). It gives
     `RationalFixedCoefficientFinitenessStatement`.
6. *Orbit finiteness (VIII.1.2).*
   `RationalFixedCoefficientFinitenessStatement.orbitFiniteness` derives
   `RationalDiscreteSeriesOrbitFinitenessStatement` from conjunct 5.
7. *`GL_n` at `GL_n(𝒪_F)`.* `generalLinearSourcePlancherelReduction`
   specializes the component continuity and conjuncts 1–4 to `GL_n` with the
   diagonal torus and its integral compact, giving
   `GeneralLinearSourcePlancherelStatement`.
8. *Realization for `GL_n`.* `generalLinearSourcePlancherelRealizationReduction`
   takes conjuncts 7 and 6. It gives
   `GeneralLinearSourcePlancherelRealizationStatement`: source data for
   `GL_n` at the diagonal torus, a cocharacter with strictly decreasing
   coordinates and the compact `GL_n(𝒪_F)`, on which
   `RationalSourceFourierData.PlancherelStatement` holds, together with the
   local form of Théorème VIII.1.2 for `GL_n`.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
[DOI](https://doi.org/10.1017/S1474748003000082), registered as
`waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
Printed page = PDF page + 234.

- I.1, printed p. 240: the special maximal compact subgroup and the
  normalization of the Haar measures.
- Lemme VI.2.2, printed p. 298, and Proposition VI.3.1, printed p. 302.
- Remarque VII.2.4 and Théorème VII.2.5, printed p. 320.
- VIII.1, printed pp. 320–321: Théorème VIII.1.1, the assertions (1)–(3)
  and Théorème VIII.1.2, proved together by induction on the semisimple rank.
- Remarque VIII.2.2, printed p. 322.
- Proposition VIII.4.1, printed p. 327, and VIII.5, printed pp. 331–332,
  where the induction is completed.

The source proves these theorems at one special maximal compact subgroup and
does not state their collection or the reduction to the two wave-packet
results separately; the proof above follows its order of deduction.
