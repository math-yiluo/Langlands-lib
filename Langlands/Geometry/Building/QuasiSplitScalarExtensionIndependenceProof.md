# Proof of the choice independence of the quasi-split scalar extension

Source of the statement: Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`, §7.9.2, printed p. 275
(PDF p. 306).

## Statement

`Langlands.Geometry.Building.quasiSplitScalarExtensionIndependence :
QuasiSplitScalarExtensionIndependenceStatement` proves the statement of the module
`QuasiSplitScalarExtensionIndependenceStatement`: for two choices `(K_i, P_i, C_i, a_i)`,
`i = 1, 2`, of a finite Galois splitting field containing `ℓ`, a Galois-compatible pinning, building
data of `G ×ₖ ℓ` and a largest split subtorus, and an isomorphism `e : C₁.S ≅ C₂.S` compatible
with the inclusions,

`C₁.buildingComparison C₂ e (Iso.refl _) h (θ₁ x) = θ₂ x`,

where `θ_i` is the embedding of `quasiSplitFiniteSeparableExtension hv hH P_i B hj_i hjc_i C_i a_i
ha_i hCa_i`.

## Proof

The proof does not compare Chevalley points directly. It uses that the embedding
`quasiSplitFiniteSeparableExtension` factors through a split extension over a Galois splitting
field (module `ScalarExtensionIndependence.TowerFactorization`), and that maps satisfying the
Galois characterization `IsGaloisScalarExtension` into a split apartment class are unique
(`existsUnique_pinnedGaloisBuildingExtension`). It has three steps.

1. **A common splitting field.** By `Langlands.FieldTheory.exists_finiteGalois_containing_over`
   there is a finite Galois extension `K₃/k` containing `K₁` and `K₂` compatibly with `ℓ`. Then
   `K₃` is finite Galois over `ℓ`, `K₁` and `K₂` (`Module.Finite.of_restrictScalars_finite`,
   `IsGalois.tower_top_of_isGalois`), and the tori of `P₁` and `P₂` split over `K₃`
   (`IsSplitTorus.baseChange_fieldTower`).
2. **Changing the splitting field** (module `ScalarExtensionIndependence.SplittingFieldChange`).
   For `Q_i = freshPinning P_i B hj_i K₃ hjc_i hT_i`, a pinning over `K₃` with the torus and
   inclusion of `P_i`,
   `quasiSplitFiniteSeparableExtension_embedding_eq_freshPinning` gives `θ_i x = θ'_i x`, where
   `θ'_i` is the embedding built with `K₃`, `Q_i`, `C_i` and `a_i`.
3. **Changing the pinning over one field** (module `ScalarExtensionIndependence.PinningChange`).
   `quasiSplitFiniteSeparableExtension_torusChange` for `Q₁`, `Q₂` over `K₃` gives
   `C₁.buildingComparison C₂ e (Iso.refl _) h (θ'₁ x) = θ'₂ x`.

Rewriting with step 2 for `i = 1, 2` turns the goal into step 3.

## Relation to the source

The source obtains the independence from Proposition 6.1.22, which relates the points attached
to two pinnings over `k` and over `ℓ`. The Lean proof follows another route: it identifies each
embedding with a map determined by the Galois characterization over a common splitting field,
and compares those maps with the uniqueness of that characterization. The modules
`ScalarExtensionIndependence.SplittingFieldChange`, `ScalarExtensionIndependence.PinnedTorusChange`
and `ScalarExtensionIndependence.PinningChange` describe the comparisons in detail.
