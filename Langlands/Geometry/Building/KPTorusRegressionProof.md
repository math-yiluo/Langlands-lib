# Torus regression examples for KP building data: proof of `KPTorusRegressionStatement`

The theorem `Langlands.Geometry.Building.kpTorusRegression` proves exactly
`Langlands.Geometry.Building.KPTorusRegressionStatement.{u}` of
`Langlands.Geometry.Building.KPTorusRegressionStatement`, at an arbitrary universe `u`. The
statement is the conjunction of the five torus statements of that module, and the proof is the
tuple of their five proofs in the Library, each at the same universe `u`:

1. `kpTorusBuilding : KPTorusBuildingStatement.{u}` (module
   `Langlands.Geometry.Building.KPTorusBuildingProof`): every torus;
2. `kpSplitTorusBuilding : KPSplitTorusBuildingStatement.{u}` (module
   `Langlands.Geometry.Building.KPSplitTorusBuildingProof`): split tori;
3. `kpAnisotropicTorus : KPAnisotropicTorusStatement.{u}` (module
   `Langlands.Geometry.Building.KPAnisotropicTorusProof`): anisotropic tori;
4. `kpUnramifiedNormOneTorus : KPUnramifiedNormOneTorusStatement.{u}` (module
   `Langlands.Geometry.Building.KPUnramifiedNormOneTorusProof`): the norm-one torus of an
   unramified quadratic extension;
5. `kpRamifiedNormOneTorus : KPRamifiedNormOneTorusStatement.{u}` (module
   `Langlands.Geometry.Building.KPRamifiedNormOneTorusProof`): the norm-one torus of a ramified
   quadratic extension, in every residue characteristic.

The proof adds no premise. The statement's Markdown records the sources (Kaletha–Prasad,
*Bruhat–Tits theory: a new approach*, 2023, and the corrections of 1 November 2024) and the
meaning of every object; the Markdown of each of the five modules above describes its proof.

## Provenance

This is an internal composition of the five Library theorems named above.
