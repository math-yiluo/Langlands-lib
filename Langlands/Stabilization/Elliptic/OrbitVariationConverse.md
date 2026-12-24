# The converse direction of the orbit variation criterion

Module `Langlands.Stabilization.Elliptic.OrbitVariationConverse`.

This file proves the implication "torus variation ⟹ first class of an adelic conjugate" of
`Langlands.Stabilization.Elliptic.OrbitVariationStatement` (Kottwitz, *Stable trace formula:
elliptic singular terms*, Math. Ann. 275 (1986), §6, pp. 381–384), from two inputs that appear
as hypotheses of the main theorem:

- `Langlands.Stabilization.Elliptic.CocenterApproximationStatement` (the arithmetic core:
  correction of a geometric adelic point of the centralizer torus by a geometric point of the
  torus so that, after multiplication by a derived element, it becomes a product of a derived
  element and an adelic point of `G`);
- `OrbitVariationConverse.ConjugatesByDiscrepancy r`: on points over the geometric adeles
  `B = F̄ ⊗_F 𝔸_F`, conjugating the algebraic-closure factor of `ψ(x)` equals
  `u · ψ(σ x) · u⁻¹`, where `u` is the image in `G(B)` of a lift `h` in the derived group of the
  discrepancy of `σψ` and `ψ` (`RegularDatum.IsDiscrepancy σ h`). It is the extension from
  `F̄`-points to `B`-points of the defining relation of `IsDiscrepancy`.

## Notation

- `incl : Spec B → Spec F̄` is the point given by `F̄ → B`, `c ↦ c ⊗ 1`; `ψ_B = ψ.toFun incl`.
- `torusImage r : T(B) → G(B)` is `ψ_B` composed with the inclusion of the centralizer torus `T`
  into the quasi-split form; `scMapB r : T₁(B) → T(B)` is the map from the preimage torus.
- `conj X σ` is `TensorGaloisPoint.conjugate`, Galois conjugation of the `F̄` factor.

## Lemmas

- `transport_eq`: `r.transport = torusImage r ∘ scMapB r` (composition of the two inclusions).
- `conj_affinePointsTarget`, `diag_affinePointsTarget`, `conj_diag`: Galois conjugation and the
  diagonal `F̄ → B` commute with homomorphisms of group schemes, and conjugation of a diagonal
  point is the diagonal of the conjugate point.
- `torusImage_commute`: elements `ψ_B(s)`, `s ∈ T(B)`, commute with the diagonal image of the
  regular point `ψ(γ₀)`. The image of `ψ(γ₀)` in `G(B)` is `ψ_B` of the section `γ₀`, by the
  naturality of `ψ`; `T` represents the scheme-theoretic centralizer of `γ₀`
  (a clause of `RegularDatum.IsRegularElliptic`), so its `B`-points commute with `γ₀`.
- `conj_torusImage`, `conj_derivedImage`: conjugation of `ψ_B(s)` and of derived images.

## Main theorem

`hasFirstClass_conj_of_isTorusVariation`: let `γ_A` have first class `y`, witnessed by
`g ∈ D(B)`, a cocycle `z` and pairs `(h_σ, t_σ)` with `d(g) γ_A d(g)⁻¹ = ψ(γ₀)` and
`j(t_σ) = d(g σ(g)⁻¹ h_σ)`. Let `y'/y` be a torus variation, witnessed by `t ∈ T(B)` and a
cocycle `b_σ ∈ T₁(B)` with image `t σ(t)⁻¹` in `T(B)` and image `z''` modulo `T₁(F̄)`.

1. The cocenter approximation applied to `t` and `g` gives `w ∈ T(F̄)`, `ε_σ ∈ T₁(F̄)` with image
   `w σ(w)⁻¹`, `u ∈ D(B)` and `k ∈ G(𝔸)` with `ψ_B(s) d(g) = d(u) k`, where `s = w t`.
2. Since `ψ_B(s)` commutes with `ψ(γ₀)`,
   `d(u) (k γ_A k⁻¹) d(u)⁻¹ = ψ_B(s) d(g) γ_A d(g)⁻¹ ψ_B(s)⁻¹ = ψ(γ₀)`.
3. With the same `h_σ` and `t'_σ = t_σ b_σ ε_σ`: `k` is fixed by conjugation, so
   `d(u σ(u)⁻¹ h_σ) = ψ_B(s) · d(g σ(g)⁻¹ h_σ) · ψ_B(σ s)⁻¹` by `ConjugatesByDiscrepancy`;
   this is `ψ_B(s · t_σ · σ(s)⁻¹)`, and in the commutative group `T(B)`,
   `s σ(s)⁻¹ = w σ(w)⁻¹ · t σ(t)⁻¹`, the image of `ε_σ b_σ`. Hence `j(t'_σ) = d(u σ(u)⁻¹ h_σ)`.
4. Modulo `T₁(F̄)` the class of `t'_σ` is `z_σ z''_σ`, so the first class of `k γ_A k⁻¹` is the
   product class `y · (y'/y) = y'`.
