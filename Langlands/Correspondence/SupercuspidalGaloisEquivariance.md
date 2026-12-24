# Galois equivariance of the supercuspidal correspondence

Module `Langlands.Correspondence.SupercuspidalGaloisEquivariance`, namespace
`Langlands.Henniart.Extension`.

Let `M/L` be a cyclic extension of p-adic fields of prime degree (a
`CyclicPrimeStep` `S`, with `S.base = L` and `S.top = M`). For `w ∈ W_L` write
`τ ↦ τ^w` for restriction of a Weil class of `M` along conjugation by `w`
(`weilConjugate S w`). Write `Π ↦ Π^g` for pullback of a supercuspidal class of
`GL_n(M)` along `g ∈ Gal(M/L)` applied to the matrix entries
(`S.galoisConjugate g`). The module proves that every supercuspidal
correspondence `c` over `M` satisfies

  `c(τ^w) = c(τ)^{ḡ}`, where `ḡ` is the image of `w` in `Gal(M/L)`.

This is the Galois equivariance of the local Langlands correspondence for
supercuspidal representations. The Library proves the identity, called (CI2) in
its cyclic base change route, for Henniart's rank extension:
`candidateGaloisEquivarianceReduction`. This module transfers it to every
correspondence, which by uniqueness is Henniart's construction.

## Declarations

- `stableCorrespondence : StableCorrespondenceStatement.{uK, uW, uV, uW}`.
  Henniart (2000), Théorème 4.2 (a) and the bijectivity in (b), in every rank. The
  proof is `stableCorrespondence_of_steps`, with
  - the rank-one stage `rankOneStage_of_reciprocity`;
  - the inductive step `choiceIndependenceStep_of_inputs`;
  - the surjectivity step `SupercuspidalConductor.surjectivityStepReduction`.

  These take as inputs `Langlands.Henniart.candidateExistence`,
  `Langlands.Henniart.numericalSurjectivity`,
  `Langlands.Conductor.supercuspidalPadicConductorExponent`, local reciprocity,
  local constants, the spectral conductor and the pair epsilon exponent. This is
  the composition that the proof of
  `Langlands.Correspondence.supercuspidalCorrespondence` passes to
  `supercuspidalCorrespondenceHenniartInduction`, now stated as a theorem of its own.
- `isSupercuspidalCorrespondence_extensionMap K`: Henniart's extension map
  `extensionMap K stableCorrespondence` (§4.4) is a supercuspidal correspondence
  over `K`. Each condition is the corresponding published lemma:
  `extensionMap_rankwiseBijective`, `extensionMap_dual`, `extensionMap_rankOne`,
  `extensionMap_determinant`, `extensionMap_twist` and
  `extensionMap_pairFactors`. They are assembled as in
  `henniartConstructionReduction`.
- `eq_extensionMap K hc`: a supercuspidal correspondence `c` over `K` equals that
  extension map. This is uniqueness in `supercuspidalCorrespondence`.
- `extensionMap_eq_rankExtension K n σ`: in rank `n` the extension map is
  `rankExtension K hS`, the extension of the rank-`n` stable images, where
  `hS = (stableCorrespondence p K n).1`. Both are built from a stable
  decomposition `σ = z · σ₀`. By `extensionBasis_eq`, which rests on the
  unramified-twist independence `unramifiedTwistIndependence_of_reciprocity`, the
  value does not depend on the decomposition chosen.
- `galoisConjugate_of_isSupercuspidalCorrespondence S hc k w τ`: the equivariance
  above in rank `k + 1`. Rewrite `c` as `rankExtension` by the two previous
  lemmas, then apply `candidateGaloisEquivarianceReduction`, which is (CI2) for
  `rankExtension`.

## Universes

The field universe `uK`, Weil-carrier universe `uW` and representation universe
`uV` are independent. The local-constant universe of the stable images is `uW`,
as in `HenniartConstructionReductionStatement` and
`candidateGaloisEquivarianceReduction`.

## Reference

G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n) sur un
corps p-adique*, Invent. Math. 139 (2000), §§4.3–4.4 (the rank induction and
the extension by unramified twists).
