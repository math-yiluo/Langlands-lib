# Galois conjugation of the regular datum over the geometric adeles

Supporting lemmas for `Langlands.Stabilization.Elliptic.OrbitVariationStatement`, following
the proof of Theorem 6.6 in Kottwitz, *Stable trace formula: elliptic singular terms*,
Math. Ann. 275 (1986), §§6.2–6.4. Write `K = F̄`, `Γ = Gal(F̄/F)` with its Krull topology,
`B = F̄ ⊗_F 𝔸_F`, and `σ(x)` for `TensorGaloisPoint.conjugate`, the action of `σ ∈ Γ` on
`B`-points through the first tensor factor. For `r : RegularDatum F G`, `ψ : G₀ → G` is the
isomorphism over `F̄`, `ψ_B = r.adelicIso` is `ψ` on `B`-points, `d : D → G`, and
`d_B = r.derivedImage`.

## Local constancy

- `TensorGaloisPoint.conjugate_isLocallyConstant`: for an affine group scheme `G` of finite
  type over `k` and an algebraic extension `K/k`, the orbit map `σ ↦ σ(x)` of a point `x` of `G`
  over `K ⊗_k A` is locally constant on `Gal(K/k)`. The proof uses
  `TensorGaloisPoint.exists_conjugate_eq`: some finite subextension `E` has `σ(x) = x` for all
  `σ` fixing `E`. Then `τ ↦ σ(x)` is constant on the open coset `σ · Gal(K/E)`.

## Conjugation over `B`

- `conjugate_adelicStructure`, `conjugate_affinePointsTarget`, `conjugate_derivedImage`:
  conjugation of the first tensor factor commutes with the structure map `Spec B → Spec F̄`
  and with every homomorphism of group schemes over `F` on `B`-points. In particular,
  `σ(d_B(x)) = d_B(σ(x))`.
- `conjugate_adelicIso`: if `h ∈ D(F̄)` lifts the discrepancy of `σ`
  (`r.IsDiscrepancy σ h`, i.e. `σψ = Int(d(h)) ∘ ψ ∘ σ` on `F̄`-points) and `G` is connected
  reductive, then the same relation holds on `B`-points:
  `σ(ψ_B(x)) = d_B(h) · ψ_B(σ(x)) · d_B(h)⁻¹`. Here `h` is viewed in `D(B)` by the diagonal
  map. The proof applies `RegularDatum.discrepancy_comp` (the discrepancy relation on every
  `F̄`-scheme) to `Spec B` and uses the naturality of `ψ`.

## The maximal torus over `B`

- `torusImage`: the homomorphism `T₀(B) → G(B)`, `w ↦ ψ_B(w)`, where `T₀ = r.a.torus`. Lemmas:
  `torusImage_apply`, `torusImage_injective` (the inclusion of `T₀` is a closed immersion),
  `torusImage_commute` (its image is commutative).
- `transport_eq_torusImage`: the transport of the simply connected torus `T₁ = r.a.scTorus`
  factors as `T₁(B) → T₀(B) → G(B)`.
- `conjugate_torusImage`: the discrepancy relation on the image of `T₀(B)`.

## Two lifts of one discrepancy

- `exists_scTorus_of_isDiscrepancy`: if `h` and `h'` both lift the discrepancy of `σ`, then,
  since the `F̄`-point of a rational section is fixed by Galois conjugation
  (`RegularDatum.affineMap_extendSection` of `FirstObstructionVanishing`, applied to `f = σ`),
  `d(h⁻¹h')` commutes with `ψ(γ₀)`. By the centralizer hypothesis it therefore lies in
  `ψ(T₀(F̄)) ∩ d(D(F̄))`, which is the image of `T₁(F̄)` (`RegularDatum.exists_scTorus`, which
  uses that `d` is the derived subgroup and `r.a.derived` is simply connected).
- `exists_transport_eq_of_isDiscrepancy`: over `B` this reads
  `d_B(h)⁻¹ · d_B(h') = transport(ε)` for a diagonal point `ε` of `T₁(F̄)`.
