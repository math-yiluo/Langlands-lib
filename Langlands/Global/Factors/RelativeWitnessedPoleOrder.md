# Pole formulas at `s = 0` for witnessed relative pairs

Module `Langlands.Global.Factors.RelativeWitnessedPoleOrder`.
The pole formulas for witnessed generators, and the derivation of
`Langlands.Global.PoleComparison.RelativeCertifiedPoleComparisons` from the equality
of the Weil and automorphic pairings of witnessed generators.

## Provenance

Henniart (2000), proof of Lemme 2.8, printed pp.447–448 (PDF pp.9–10), registered
`henniart-2000-simple-proof`. There the two pole orders at `s = 0` of
`L(s, Π_v × Π'^∨_v)` and of `L(s, S_v ⊗ S'^∨_v)` are computed and compared. This
module specializes the local pole formulas of `RelativeArithmeticPoleOrder` and
`RelativeAutomorphicPoleOrder` to the witnessed generators of the published
`RelativeImages`. The dual class is a derived choice: it is the actual smooth
contragredient of the local component.

## Content (namespace `Langlands.Global.PoleComparison`)

- `Langlands.VirtualRepresentation.RelativeGlobal.localComponentDualEquiv`: `(S^∨) ∘ ι` is equivalent to `(S ∘ ι)^∨`, by the identity
  map on the dual carrier, using `ι(g^{-1}) = ι(g)^{-1}`.
- `witnessed_dual_isContinuous`, `witnessed_dual_expansion`: if `w_e` expands
  `S_e ∘ ι_e` in continuous exact K0, then the dual lattice element expands
  `S_e^∨ ∘ ι_e` (`ExactExpansion.unitaryDual`, `continuousDual_ofRepresentation`).
- `witnessed_arithmeticPairLFactor`: the arithmetic factor
  `L(s, S_d ∘ ι_d ⊗ S_e^∨ ∘ ι_e)` is `unitaryPairLFactor w_d w_e^∨`
  (`unitaryPairLFactor_eq_of_expansion`, `RelativePairLFactorExact`).
- `meromorphicOrderAt_witnessedArithmeticPairFunction`: the arithmetic pole formula.
  `witnessedArithmeticPairFunction d e` has order `-⟨w_d, w_e⟩` at `0`.
  `meromorphicAt_witnessedArithmeticPairFunction` gives meromorphy everywhere.
- `witnessedLocalObject`, `witnessedDualObject`, `witnessedDualClass`,
  `witnessedDualClass_isSmoothDual`: the local component of a witnessed generator,
  its actual smooth contragredient (`IrreducibleAdmissibleRep.contragredient`) and
  that class. The class is a smooth dual in the sense of `IsSmoothDual`.
- `witnessedDualObject_support`: the contragredient is supported on `a_e^∨`
  (`isUnitaryLatticeSupport_contragredient`).
- `witnessed_rootMultiplicity_one`, `meromorphicOrderAt_witnessedAutomorphic`: the
  automorphic pole formula. For every nontrivial `ψ` and every self-dual `ν`, the
  certified pair L-polynomial `P` of the local component of `d` and the dual class of
  `e` has `rootMultiplicity 1 P = ⟨a_d, a_e⟩`, so `1/P(q^(-s))` has order
  `-⟨a_d, a_e⟩` at `0`.
- `relativeCertifiedPoleComparisons_of_pairing_eq`: if
  `⟨w_d, w_e⟩ = ⟨a_d, a_e⟩` for all witnessed generators, then
  `RelativeCertifiedPoleComparisons F E c v ψ` holds for every nontrivial `ψ`. The
  self-dual measure exists by `Correspondence.existsUnique_localSelfDualMeasure`.
  For each self-dual `ν`, the pair-factor data take the contragredient dual classes
  and the polynomials of `exists_isAutomorphicPairLPolynomial`, with no omitted
  places, right boundary `1`, and a holomorphic nonzero left boundary from
  `exists_regularPairComparisonsAt`. Both pole formulas then give equal orders.
