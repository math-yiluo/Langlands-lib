# Existence of the canonical extension, given the levelwise computation

`canonicalExtensionExistence_of_levelSecond` derives
`CanonicalExtensionExistenceStatement` of `Langlands.Endoscopy.Rigid.GerbeStatement` from
`LevelSecondCohomologyStatement`, the computation of `H²(Γ, u_{E/F,n})` in the proof of
Theorem 3.1 of T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184
(2016), printed pp. 571–572 (source id `kaletha-rigid-inner-forms-2016`). The file takes that
statement as a hypothesis and does not prove it.

## Proof

Fix `F`, `K` and `inv` with `IsLocalInvariant F K inv`. Three facts are used:

- `K` has characteristic `0`: `F` has characteristic `0` by `charZero_of_isLocalInvariant` of
  the Library module `Langlands.Endoscopy.Rigid.LevelVanishing`, and `F → K` is injective.
- `𝓘₀` has a cofinal tower of levels (`nonempty_levelTower`, in
  `Langlands.Endoscopy.Rigid.CanonicalExtension.Tower`).
- `inv` is additive (`IsLocalInvariant.map_add`, `Langlands.Endoscopy.Rigid.ArchimedeanGalois`).

`exists_isCanonical_of_levelSecond` (`Langlands.Endoscopy.Rigid.CanonicalExtension.Construction`)
then gives the extension. It is the crossed product of `Γ` and `u(K)` along the limit of
canonical level cocycles chosen compatibly along the tower.
