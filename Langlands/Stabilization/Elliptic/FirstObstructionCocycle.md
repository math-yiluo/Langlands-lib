# The cocycle of the first obstruction

Supporting lemmas for `Langlands.Stabilization.Elliptic.FirstObstructionStatement`
(Kottwitz 1986, §6.2). Write `K = F̄`, `B = F̄ ⊗ 𝔸`, `Γ = Gal(F̄/F)`, `ψ : G₀ → G` the inner
twist over `F̄`, `D` the derived group of `G` with `d : D → G`, and `T` the simply connected
torus of the datum (the preimage of the centralizer `T₁` of `γ₀` in the simply connected cover
of the derived group of `G₀`). If `g ∈ D(B)` conjugates the image of `γA ∈ G(𝔸)` to the
diagonal image of `ψ(γ₀)`, and `h_σ ∈ D(K)` is a discrepancy for `σ` (that is,
`σ(ψ) = Int(d(h_σ)) ∘ ψ`), Kottwitz's cocycle is `σ ↦ g σ(g)⁻¹ h_σ`, read in `T(B)`. This module
proves that these elements lie in the image of `T(B)`, that the cocycle identity holds up to
diagonal points of `T(K)`, and that changing `g` changes the cocycle by a coboundary up to such
points. The statements are on points; `transport : T(B) → G(B)` is `ψ` applied to the image of
`T` in `G₀`, and `derivedImage : D(B) → G(B)` is `d` on points.

Galois conjugation over the geometric adeles (`σ` acts on `B` through `σ ⊗ id`):

- `conjugate_geometricDiagonal`, `conjugate_comp`, `derivedImage_conjugate`,
  `derivedImage_geometricDiagonal`: conjugation by `σ` commutes with the diagonal embedding
  `X(K) → X(B)` (on `K`-points it is `σ`), with postcomposition by morphisms of schemes, and
  with `d`. All are naturality of composition of `Spec` maps.
- `geometricDiagonal_injective`: the diagonal embedding is injective on points of an affine
  group, since `K → K ⊗ 𝔸` is injective (`𝔸` is a nonzero `F`-algebra, `F → 𝔸` injective).
- `adelicIso_conjugate`: `σ(ψ(y)) = d(h_σ) · ψ(σ(y)) · d(h_σ)⁻¹` for `y ∈ G₀(B)`. Conjugation
  by `σ ⊗ id` covers `σ` on `Spec K`, so `ψ` applied over the conjugated structure map is
  `σ(ψ)`; the discrepancy identity `discrepancy_comp` gives the formula.
- `transport_conjugate`: the resulting formula for `transport` on `T(B)`.

Discrepancies and the geometric point:

- `affineMap_geometricPoint`: `σ(ψ(γ₀)) = d(h_σ) ψ(γ₀) d(h_σ)⁻¹`, since `γ₀` is a rational
  point and so fixed by `σ`.

Points of the simply connected torus:

- `exists_transport_geometricDiagonal`: a point `v ∈ D(K)` whose image commutes with
  `ψ(γ₀)` comes from a point `s ∈ T(K)`, in the form `transport(diag s) = d(diag v)`. The
  commuting condition puts `d(v)` in `ψ(T₁(K))` (`commute_geometricPoint_iff_closure`, using
  that `T₁` represents the centralizer of `γ₀`), and `exists_scTorus` lifts a point of the
  derived group lying in `T₁` to the simply connected torus.
- `exists_transport_eq`: the same over `B`: a point `v ∈ D(B)` whose image commutes with the
  diagonal image of `ψ(γ₀)` is `transport t` for some `t ∈ T(B)`
  (`commute_geometricPoint_iff`, `exists_scTorus`).
- `transport_commute`: conversely, every `transport t` commutes with the diagonal image of
  `ψ(γ₀)`.

The cocycle:

- `defect g σ h := g · σ(g)⁻¹ · diag(h)` in `D(B)`; `derivedImage_defect` computes its image
  in `G(B)`.
- `Conjugates γA g`: `d(g) · γA · d(g)⁻¹ = diag(ψ(γ₀))` in `G(B)`, with `γA` viewed in
  `G(B)` by extension of scalars.
- `defect_commute`: if `Conjugates γA g` and `h` is a discrepancy for `σ`, then
  `d(defect g σ h)` commutes with `diag(ψ(γ₀))`. Apply `σ` to the defining identity of
  `Conjugates`; `γA` is fixed by `σ` (`conjugate_extend`) and `σ(ψ(γ₀))` is computed by
  `affineMap_geometricPoint`, so `d(σ(g)) γA d(σ(g))⁻¹ = d(h) ψ(γ₀) d(h)⁻¹`; combining the two
  conjugation identities gives the commutation.
- `exists_geometricDiagonal_cocycle`: for discrepancies `h_σ, h_τ, h_{στ}` and points
  `t_σ, t_τ, t_{στ} ∈ T(B)` with `transport t_ρ = d(defect g ρ h_ρ)`, the cocycle defect
  `t_{στ}⁻¹ · t_σ · σ(t_τ)` is the diagonal image of a point of `T(K)`. Proof: the element
  `v = h_{στ}⁻¹ σ(h_τ) h_σ ∈ D(K)` commutes with `ψ(γ₀)`, because `h_{στ}` and `σ(h_τ) h_σ`
  both conjugate `ψ(γ₀)` to `στ(ψ(γ₀))` (`affineMap_comp`), so
  `exists_transport_geometricDiagonal` gives `s ∈ T(K)` with `transport(diag s) = d(diag v)`.
  A group computation expresses `diag v` through the three defects, and `transport` is
  injective (`transport_injective`), so `diag s = t_{στ}⁻¹ · t_σ · σ(t_τ)`.
- `exists_geometricDiagonal_coboundary`: if `transport s = d(g' g⁻¹)` and `t, t'` represent the
  defects of `g, g'` for discrepancies `h, h'` of the same `σ`, then
  `t'⁻¹ · s · t · σ(s)⁻¹` is the diagonal image of a point of `T(K)`. The same argument with
  `v = h'⁻¹ h`, which commutes with `ψ(γ₀)` because `h` and `h'` both conjugate `ψ(γ₀)` to
  `σ(ψ(γ₀))`.
