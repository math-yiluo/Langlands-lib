# Proof that the Albanese property of a curve is stable under finite separable base change

The module `Langlands.AbelianScheme.CurveAlbaneseBaseChangeProof` proves
`Langlands.AbelianScheme.CurveAlbaneseBaseChangeStatement`
(`Langlands/AbelianScheme/CurveAlbaneseBaseChangeStatement.lean`) as the
theorem `Langlands.AbelianScheme.curveAlbaneseBaseChange`, for every
universe `u`: if `L → L'` is a finite separable field extension, `C` is a
smooth proper geometrically connected curve over `L` and `(J, F)` has the
Albanese property of `C`, then the base change `F'` of `F` to `L'` exists
with the stated first component, and `(J ×_L L', F')` has the Albanese
property of `C ×_L L'`.

## Proof

The theorem applies two results from the Library.

1. `Langlands.AbelianScheme.CurveAlbaneseWeilRestriction.curveAlbaneseBaseChange_of_weilRestriction`
   (`Langlands/AbelianScheme/CurveAlbaneseBaseChangeOfWeilRestriction.lean`)
   proves the implication
   `FiniteSeparableWeilRestrictionStatement.{u} → CurveAlbaneseBaseChangeStatement.{u}`.
   Given the Weil restriction `R = Res_{L'/L} B'` of every abelian
   scheme `B'` over `L'`, with its counit `ε : R ×_L L' ⟶ B'`, the bijection
   `p ↦ (p ×_L L') ≫ ε` for the test schemes `C ×_L C` and `J`
   carries the Albanese property of `(J, F)` over `L` to that of
   `(J ×_L L', F ×_L L')` over `L'`.
2. `Langlands.AbelianScheme.finiteSeparableWeilRestriction` proves
   `Langlands.AbelianScheme.FiniteSeparableWeilRestrictionStatement`
   (`Langlands/AbelianScheme/FiniteSeparableWeilRestrictionStatement.lean`):
   along a finite separable field extension `L → L'`, every abelian scheme
   over `L'` has a Weil restriction to `L` that is an abelian scheme, with a
   counit that is a homomorphism (Bosch, Lütkebohmert and Raynaud,
   *Néron models*, §7.6).

The proof term applies the first result to the second.
