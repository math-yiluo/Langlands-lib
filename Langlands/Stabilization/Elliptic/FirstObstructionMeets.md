# A trivial first obstruction class gives a rational point in the derived adelic orbit

`meetsByDerived_of_hasFirstClass_one` proves one direction of the vanishing criterion in
`FirstObstructionStatement` (Kottwitz, *Stable trace formula: elliptic singular terms* (1986),
§§6.1–6.3, pp. 381–382). For a regular elliptic datum `r` and an adelic point `γA`,
`r.HasFirstClass γA 1` implies `r.MeetsByDerived γA`: some `h ∈ D(𝔸_F)` conjugates `γA`
into the rational points of `G`.

Write `B = F̄ ⊗_F 𝔸_F`, `T₁` for the simply connected torus `r.a.scTorus`, `d` for the map
from `D` to `G`, and `j` for `transport : T₁(B) → G(B)`.

## Helper results

- `exists_transport_geometricDiagonal_eq`: for `m ∈ T₁(F̄)`, the point `j(m)` is the image
  under `d` of a diagonal point of `D(F̄)`. Over the test scheme `Spec F̄`,
  `exists_derived_of_scTorus` lifts `ψ` of the image of `m` in `G₀(F̄)` to `D(F̄)`, and
  `adelicIso_geometricDiagonal` compares the two diagonals.
- `exists_derivedImage_eq_transport`: every `j(s)` with `s ∈ T₁(B)` is `d(u)` for some
  `u ∈ D(B)`, again by `exists_derived_of_scTorus`, now over `Spec B`.
- `extend_affinePointsTarget`: extending scalars from `𝔸_F` to `B` commutes with `d`.
- `defect_mem_range_of_coboundary`: let `g ∈ D(B)`, let `h` be a discrepancy for `σ`, and
  let `t ∈ T₁(B)` with `j(t) = d(g σ(g)⁻¹ h)`. Suppose `s⁻¹ t σ(s)` is diagonal for some
  `s ∈ T₁(B)`, and `d(u) = j(s)`. Then `(u⁻¹ g) σ(u⁻¹ g)⁻¹` is a diagonal point of `D(B)`.
  With `transport_conjugate`, the image under `d` of `(u⁻¹ g) σ(u⁻¹ g)⁻¹ h` is
  `j(s⁻¹ t σ(s))`. By the first helper this is `d` of a diagonal point, and
  `derivedImage_injective` removes `d`.

## The proof

Take the witness `(g, z)` of `HasFirstClass γA 1`. The class of `z` is the neutral class, so
`z_σ = b · σ(b)⁻¹` for some `b ∈ T₁(B)/T₁(F̄)`, and `b` is the class of some `s ∈ T₁(B)`.
For each `σ`, the representative `t_σ` of `z_σ` then makes `s⁻¹ t_σ σ(s)` diagonal. Choose
`u ∈ D(B)` with `d(u) = j(s)`. Since `j(s)` commutes with the diagonal image of `ψ(γ₀)`
(`transport_commute`), `g₁ = u⁻¹ g` still conjugates the image of `γA` to `ψ(γ₀)`. By
`defect_mem_range_of_coboundary`, every `g₁ σ(g₁)⁻¹` is diagonal. Since `D` is simply
connected, `exists_geometricDiagonal_mul_extend` (in `FirstObstructionHasse`) writes
`g₁ = c · a` with `c ∈ D(F̄)` diagonal and `a ∈ D(𝔸_F)`. Then the image of
`d(a) γA d(a)⁻¹` in `G(B)` is the diagonal image of `d(c)⁻¹ ψ(γ₀) d(c)`. Since `G` is affine,
`exists_extendSection_of_extend_mem_range` (in `FirstObstructionDescent`) makes
`d(a) γA d(a)⁻¹` a rational point, which is `MeetsByDerived γA` with `h = a`.
