# The orbit map near a point of a Cartan subspace

Module `Langlands.Endoscopy.LieKernel.WeylOrbitChart`.

Setting as in `Langlands.Endoscopy.LieKernel.WeylCosetChart`: a group `G` with an exponential
chart `e` on `Y = 𝔱 ⊕ 𝔮`, read in a complete normed algebra `A` through `i : Y →L[F] A` and
`ρ : G →* A`, and an action of `G` on `Y` by conjugation in `A`
(`i (g • y) = ρ g * i y * ρ g⁻¹`). In the application `Y` is the Lie algebra of a `p`-adic group,
`𝔱` a Cartan subalgebra, `𝔮` the image of `ad x` for a regular `x ∈ 𝔱`, `H` the torus
centralizing `𝔱`, and the action is the adjoint action.

The module proves the change of variables for the orbit map `𝔱 × H \ G → Y`,
`(v, H g) ↦ g⁻¹ • v`, behind the Weyl integration formula on the Lie algebra (the map `β` of
R. E. Kottwitz, *Harmonic analysis on reductive p-adic groups and Lie algebras*, in *Harmonic
Analysis, the Trace Formula, and Shimura Varieties*, Clay Math. Proc. 4 (2005), (7.2.1), whose
Jacobian `D(X) = det(ad X; 𝔤/𝔱)` is (7.2.2), p. 422; its fibres are described in §7.6, p. 423).
The measures here are not those of Kottwitz's volume forms: `dZ` on `𝔱`, `dQ` on `𝔮`, the
invariant measure `dX = (dZ ⊗ dQ).map sumEquiv` on `Y`, and a quotient measure `ν` on `H \ G`
which near the base coset is the image of `(a / b) · dQ` under `w ↦ H e(w)`
(`WeylCosetChart.cosetChart`). Near `(z₀, H g₀)` the map carries `ρZ dZ ⊗ ν` to `dX` when the
density `ρZ` on `𝔱` is constant near `z₀` with `ρZ(z₀) · (a / b) · δ = 1`, where
`dQ.map D = δ • dQ` for the restriction `D` of `ad z₀` to `𝔮`. For a Haar measure `dQ`,
`δ = |det(ad z₀)|_𝔮|⁻¹`, so the density is `ρZ(z₀) = (b / a) · |det(ad z₀)|_𝔮|`. Globally, on an open set `B ⊆ 𝔱` of such points, it
covers `orb '' (B × H \ G)` `n` times, where `n` is the common number of preimages in
`B × H \ G` (not in all of `𝔱 × H \ G`) of each point of that image.

## Contents

1. `orbitMap e 𝔱 𝔮 (v, w) = (e w)⁻¹ • v`, the orbit map in the coordinates `𝔱 × 𝔮`.
2. `orbitChart`: let `d : Y →L[F] Y` be the bracket with `z₀ ∈ 𝔱`
   (`i (d m) = i z₀ * i m - i m * i z₀`), and suppose it restricts to a continuous linear
   automorphism `D` of `𝔮` with `dQ.map D = δ • dQ`. Then there is `R > 0` such that for every
   `0 < r ≤ R`, `orbitMap` is injective on the closed ball of radius `r` about `(z₀, 0)` and
   carries `dZ ⊗ dQ` restricted to that ball to `δ • (dZ ⊗ dQ).map sumEquiv` restricted to the
   image.
3. `localChart`: assume the hypotheses of `WeylCosetChart.cosetChart` and of `orbitChart`, and
   also:
   - `ν` is s-finite;
   - the invariant measure `dX = (dZ ⊗ dQ).map sumEquiv` is `G`-invariant;
   - the density `ρZ : 𝔱 → ℝ≥0∞` is constant near `z₀`, with
     `ρZ z₀ · (a / b) · δ = 1`;
   - `orb : 𝔱 × H \ G → Y` is continuous with `orb (v, H g) = g⁻¹ • v`.

   Then every point `(z₀, q₀)` has an open neighbourhood `s` on which `orb` is a measurable
   embedding, and `orb` carries `(ρZ dZ ⊗ ν)` restricted to `s` to `dX` restricted to `orb '' s`.
4. `map_orbit`: let `B ⊆ 𝔱` be open, `ρZ` locally constant on `B` and zero off `B`. Suppose that
   at every `z₀ ∈ B` the data `d`, `D`, `δ` of (2) exist with `ρZ z₀ · (a / b) · δ = 1`, and that
   every point of `orb '' (B × H \ G)` has exactly `n > 0` preimages in `B × H \ G` (the
   fibre in all of `𝔱 × H \ G` may be larger).
   Then `orb` carries `ρZ dZ ⊗ ν` to `n · dX` restricted to `orb '' (B × H \ G)`.

## Proofs

(2) Let `L : 𝔱 × 𝔮 ≃L Y` be `(v, w) ↦ v + D w`. By
`WeylExpChart.hasStrictFDerivAt_orbit` and the chain rule through the inclusion
`𝔱 × 𝔮 → Y × Y`, `orbitMap` has strict derivative `L` at `(z₀, 0)`.
`Langlands.Analysis.local_map_restrict_eq_of_hasStrictFDerivAt` (in
`Langlands/Analysis/NonarchimedeanChangeOfVariables.lean`) gives `R` such that on every closed
ball of radius `r ∈ (0, R]` the map is a bijection onto its image and carries `dZ ⊗ dQ` to
`(dZ ⊗ dQ).map L` there. Since `L = sumEquiv ∘ (id × D)`, `(dZ ⊗ dQ).map L` is
`(dZ ⊗ D_* dQ).map sumEquiv = δ • (dZ ⊗ dQ).map sumEquiv`.

(3) Take `R₂` from `cosetChart`, `R₃` from (2), and `ε` with `ρZ = ρZ z₀` on the ball of radius
`ε` about `z₀`. Choose `t ∈ F` with `0 < ‖t‖ < min(R₂, R₃, ε)` (`NormedField.exists_norm_lt`)
and put `r = ‖t‖`. Let `Q`, `Bz` be the closed balls of radius `r` about `0 ∈ 𝔮` and `z₀ ∈ 𝔱`,
`c w = H e(w)`, `g₀` a representative of `q₀`, and `T` right translation by `g₀` on `H \ G`.
Put `W = (T ∘ c) '' Q` and `s = Bz × W`, and let `Ψ = id × (T ∘ c)`, so that `s = Ψ '' (Bz × Q)`
and `Bz × Q` is the closed ball of radius `r` about `(z₀, 0)`. Since
`orb (v, H e(w) g₀) = g₀⁻¹ • ((e w)⁻¹ • v)`, we have `orb ∘ Ψ = (g₀⁻¹ • ·) ∘ orbitMap`.

- `(z₀, q₀) ∈ s` because `e 0 = 1`. `s` is open: `Bz` is open (ultrametric), and `W` is the
  image under the homeomorphism `T` of the open range of the open embedding of `cosetChart`.
- `s` is compact, `orb` is continuous on it, and `orb` is injective there because `orbitMap` is
  injective on the ball (2) and `g₀⁻¹ • ·` is injective. A continuous injection of a compact
  space into a Hausdorff space is a closed embedding, hence a measurable embedding.
- Measures. On `Bz` the density is constant, so `ρZ dZ` restricted to `Bz` is
  `ρZ z₀ · dZ` restricted to `Bz`. By right invariance of `ν` (`IsCompatible.right_invariant`) and
  `cosetChart`, `ν` restricted to `W` is the image of `(a/b) · dQ` restricted to `Q` under
  `T ∘ c`. Hence `(ρZ dZ ⊗ ν)` restricted to `s` is the image under `Ψ` of
  `ρZ z₀ · (a/b) · (dZ ⊗ dQ)` restricted to `Bz × Q`. Applying `orb`, and using
  `orb ∘ Ψ = (g₀⁻¹ • ·) ∘ orbitMap`, (2) and `ρZ z₀ · (a/b) · δ = 1`, gives `dX` restricted to
  `orbitMap '' (Bz × Q)`, moved by `g₀⁻¹ • ·`. Invariance of `dX` under `g₀⁻¹` turns this into
  `dX` restricted to `orb '' s`.

(4) `S = B × H \ G` is open, and `(ρZ dZ ⊗ ν)` is carried by `S`: its complement `Bᶜ × H \ G`
has measure `(∫_{Bᶜ} ρZ dZ) · ν(H \ G) = 0`. The quotient `H \ G` is second countable
(`IsOpenQuotientMap.secondCountableTopology` applied to the quotient map). By (3), every point
of `S` has an open neighbourhood on which `orb` is a measurable embedding with the right
push-forward. `Langlands.Analysis.map_restrict_eq_smul_of_locally` (in
`Langlands/Analysis/OpenBranchPushforward.lean`), with the fibre count `n`, gives the result.
