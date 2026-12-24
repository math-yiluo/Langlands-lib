# Toral data along an isomorphism of Galois lattices

Module `Langlands.Endoscopy.TransferFactor.ToralTransport`.

Source of the definitions: R. P. Langlands and D. Shelstad, *On the definition of transfer
factors*, Math. Ann. 278 (1987), §2.2 (`a`-data and χ-data), §3.3 (`Δ_II`) and §3.6 (`Δ_IV`). The
definitions themselves are in the module `Langlands.Endoscopy.TransferFactor.Toral` and its
imports.

Fix lattices `X`, `X'` with actions `ρ`, `ρ'` of `Aut(K/F)` and an isomorphism `e : X ≃+ X'` that
commutes with the actions. Data on `X'` are compared with data on `X` through their values on the
image of `e`: an `a`-datum `a'` on `X'` corresponds to `a` when `a'(e α) = a(α)`, and similarly
for χ-data and for the character values `γ'(e x) = γ(x)` of rational points.

## Contents

- `rootFieldUnits_congr`, `pmRootFieldUnits_congr`, `isSymmetric_congr`, `isRootNorm_congr`: the
  units of the fields `F_α` and `F_{±α}`, the symmetry of a root and the norm condition are
  unchanged when `α` is replaced by `e α`, because `σ` fixes (or negates) `e α` exactly when it
  fixes (or negates) `α`.
- `mem_congr_iff`, `IsGaloisRootSet.congr`: Galois-stable root sets correspond (`e α ∈ R' ↔ α ∈ R`).
- `IsADatum.congr`, `IsChiDatum.congr`: `a`-data and χ-data (LS §2.2) on `R` give `a`-data and
  χ-data on `R'` with the corresponding values.
- `IsRationalPoint.congr`: rational points correspond.
- `rootArgument_congr`, `deltaII_congr`: the arguments `(α(γ) − 1)/a_α` correspond, and the factor
  `Δ_II` of LS (3.3) (the Library's `deltaII`) is unchanged when the roots, the roots from `H`, the
  `a`-data, the χ-data and the point are carried along `e`. The proof reindexes the product along
  `e`.
- `weylDiscriminant_congr`: the Weyl discriminant (the Library's `weylDiscriminant`), used by
  `Δ_IV` (LS §3.6), is unchanged when the roots and the point are carried along `e`.
