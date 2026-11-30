# Clozel's prescribed one-split-place division algebra

`Langlands.Shimura.FiniteUnitary.clozelOnePlaceExistence` proves
`Langlands.Shimura.FiniteUnitary.ClozelOnePlaceExistenceStatement E K n v₀`
for every totally real number field `E : Type u`, every totally complex
quadratic extension `K : Type v` of `E` (independent universes), every rank `n`
and every finite place `v₀` of `E`. Under the hypotheses of the statement,
namely `1 < n`, `v₀` split in `K`, and `n` odd, or `4 ∣ n`, or `n` even with
`[E : ℚ]` even, it gives a carrier `A : Type (max u v)` with its `E`- and
`K`-algebra structures and a `CentralSimpleUnitaryData E K A n` that is a
division algebra, has Harris signature, is division at every completion of
`K` above `v₀`, and has the maximal-Witt quasi-split model at every other
finite place of `E`. This covers every rank and parity case of the statement,
including rank two over a field of even real degree.

This is Laurent Clozel, *Représentations galoisiennes associées aux
représentations automorphes autoduales de GL(n)*, Publications mathématiques
de l'IHÉS 73 (1991), 97–145, Proposition 2.3(i),(ii), printed p. 105, the
remark between its statement and its proof, which allows the split place to be
prescribed, and its proof, printed pp. 105–106. The local invariants and their
compatibility are the displays (2.1)–(2.3) and Lemmas 2.1–2.2 of §2, printed
pp. 101–105.

## Proof

The proof applies `clozelOnePlaceExistence_of_localProfile` (module
`Langlands.Shimura.Unitary.ClozelOnePlaceExistenceReduction`), which proves
that `UnitaryLocalProfileRealizationStatement E K` implies the statement for
every `n` and `v₀`, to `unitaryLocalProfileRealization E K` (module
`Langlands.Shimura.Unitary.UnitaryLocalProfileRealization`), which proves
`UnitaryLocalProfileRealizationStatement E K`.

The two imported theorems do the mathematical work.

- `clozelOnePlaceExistence_of_localProfile` chooses a real embedding `τ₀` of
  `E` and applies the realization theorem to the profile supported on the
  single place `v₀`, with residue `1` in `ZMod n` at a chosen place of `K`
  above `v₀`, `n − 1` positive lines at `τ₀` and `n` at every other real
  embedding. The parity hypothesis is exactly what makes this profile
  compatible: in even rank the split residue and the single negative line
  contribute `1 + 1`, and `[E : ℚ] · (n/2)` is even when `4 ∣ n` or `[E : ℚ]`
  is even. The two completed invariants above `v₀` are `±1/n`, of order `n`,
  so `isDivisionAt_of_brauer_order` gives division at both places of `K` over
  `v₀`, and `isDivision_of_isDivisionAbove` gives global division. The real
  signature charts give `HasHarrisSignature`, and the finite charts give the
  quasi-split models away from `v₀`.
- `unitaryLocalProfileRealization` constructs the global algebra and
  involution from the compatible local data. Both parities start from the
  signed Brauer algebra with the prescribed invariants at the split places and
  an involution with the prescribed real signatures. In odd rank the
  odd-dimensional local Hermitian decomposition gives the quasi-split models at
  the nonsplit finite places. In even rank Brauer reciprocity and the
  compatibility equation make the set of nonsplit places with a
  signed-determinant norm defect even, and one positive symmetric twist
  corrects those defects while preserving the real signatures and the
  underlying algebra.

The companion theorem
`realReflexField_eq_distinguishedImage_of_onePlaceParity` in the reduction
module takes an imaginary quadratic field `F`, a ring map `j : F →+* K`, an
embedding `τF : F →+* ℂ` and Harris signature charts
`C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τF)`
for the Harris CM section `harrisCMSection E j τF`. Under the same parity
hypothesis it proves `D.realReflexField C = C.distinguishedImage`, also in
rank two. The existence theorem does not supply `F`, `j`, `τF` or the charts
`C`: they are inputs of the companion theorem.
