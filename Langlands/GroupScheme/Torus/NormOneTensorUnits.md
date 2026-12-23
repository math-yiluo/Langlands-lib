# Points of the norm-one torus as tensor units, and its Kummer classes

Module: `Langlands.GroupScheme.Torus.NormOneTensorUnits`, namespace
`Langlands.GroupScheme.WeilGm`.

Let `B/F` be a finite field extension and `E¹ = normOne (CommRingCat.of F) B` the norm-one torus,
the kernel of the norm `R_{B/F} 𝔾_m → 𝔾_m`. For an `F`-algebra `R` the points `E¹(R)` are the
units of `B ⊗_F R` of norm `1`. This module makes that description explicit, proves Galois
descent for `B ⊗_F K` when `K/F` is Galois (possibly infinite), and computes the Kummer classes
of square roots in `E¹` when `[B : F] = 2`. The last two results are the norm-one case of the
classical identification `H¹(Γ, E¹(K)) ≅ F^× / N(B^×)` (Hilbert 90 for `R_{B/F} 𝔾_m` together
with the norm sequence `1 → E¹ → R_{B/F} 𝔾_m → 𝔾_m → 1`), restricted to the classes of the
Kummer cocycles `σ ↦ σ(√a)/√a`.

## Points

- `normOneUnitMap R : E¹(R) →* (B ⊗_F R)ˣ` is the inclusion `normOneι` of `E¹` into
  `R_{B/F} 𝔾_m` on `R`-points, followed by `affineUnitsEquiv`, the identification of the
  `R`-points of `R_{B/F} 𝔾_m` with `(B ⊗_F R)ˣ`.
- `normOneUnitMap_injective`: it is injective (`normOneι` is a kernel, hence a monomorphism).
- `tensorNormUnits_normOneUnitMap`: its values have norm `1` (`tensorNormUnits`, the norm of
  `B ⊗_F R` over `R`, through `norm_affineUnits`).
- `exists_normOneUnitMap_eq`: conversely every unit of norm `1` is in its image
  (`kernelPointsEquiv`).
- `normOneUnitMap_naturality`: it commutes with every change of coefficients `R → R'`, acting
  on the right factor of `B ⊗_F R`.

## Galois descent

Let `K/F` be a field extension; `tensorAction F B K σ` is the action of `σ ∈ Aut(K/F)` on the
right factor of `B ⊗_F K`.

- `normOneUnitMap_smul`: the Galois action on `E¹(K)` corresponds to `tensorAction` (the case
  `R → R'` equal to `σ` of `normOneUnitMap_naturality`).
- `exists_tmul_one_of_fixed`: if `K/F` is Galois and `y ∈ B ⊗_F K` is fixed by every
  automorphism of `K/F`, then `y = b ⊗ 1` for some `b ∈ B`. Proof: write
  `y = Σ_i β_i ⊗ c_i(y)` for an `F`-basis `β` of `B`; the coordinates `c_i` are
  Galois-equivariant, so each `c_i(y)` is fixed by `Gal(K/F)` and lies in `F`
  (`InfiniteGalois.mem_bot_iff_fixed`, which does not need `K/F` finite).
- `exists_leftTensorUnit_eq_of_fixed`: the same for units, with `b ∈ Bˣ`.
- `leftTensorUnit_injective`: `b ↦ b ⊗ 1`, `Bˣ → (B ⊗_F K)ˣ`, is injective.
- `eq_neg_one_of_fixed`: a Galois-fixed unit `ζ ≠ 1` of `B ⊗_F K` with `ζ² = 1` is `-1`
  (descend to `b ∈ Bˣ` with `b² = 1`, `b ≠ 1`; in the field `B`, `b = -1`).
- `rightTensorUnit : Kˣ →* (B ⊗_F K)ˣ` is `s ↦ 1 ⊗ s`, and `tensorAction_rightTensorUnit`
  says `σ(1 ⊗ s) = 1 ⊗ σ(s)`.

## Kummer classes

Assume `[B : F] = 2`, `K/F` Galois, `a ∈ F^×` and `ρ ∈ K^×` with `ρ² = a`. The cochain
`σ ↦ (1 ⊗ ρ) · σ(1 ⊗ ρ)⁻¹` has values of norm `ρ² / σ(ρ)² = 1` in `B ⊗_F K` (the module does
not state this separately). The two results below say that it is a coboundary in the norm-one
units exactly when `a` is a norm from `B^×`.

- `exists_kummer_coboundary`: if `a = N(u)` with `u ∈ B^×`, then this cochain is
  `σ ↦ t⁻¹ · σ(t)` for the norm-one unit `t = (u ⊗ 1) · (1 ⊗ ρ)⁻¹`
  (`tensorNormUnits_left`, `tensorNormUnits_scalar`).
- `mem_range_norm_of_kummer_coboundary`: conversely, if it is `σ ↦ t⁻¹ · σ(t)` for a unit `t`
  of norm `1`, then `t · (1 ⊗ ρ)` is Galois-fixed, so it is `u ⊗ 1` with `u ∈ B^×`
  (`exists_leftTensorUnit_eq_of_fixed`), and taking norms gives `N(u) = N(t) · ρ² = a`.
