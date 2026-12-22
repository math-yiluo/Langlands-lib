# Points of an inner twisting over the geometric adeles

Supporting lemmas for `Langlands.Stabilization.Elliptic.FirstObstructionStatement`
(Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §6.2–6.3).
Throughout, `r : RegularDatum F G` gives a group `G₀` over a number field `F`, a choice of
maximal torus `T₀ ⊂ G₀` and derived group, a section `γ₀`, an isomorphism `ψ` of `G₀` and `G`
over `F̄`, and `d : D ⟶ G`. Write `B = F̄ ⊗_F 𝔸_F`.

- `adelicStructure F` is `Spec B → Spec F̄` (first tensor factor) and `adelicIso r` is `ψ` on
  `B`-points, `G₀(B) ≃* G(B)`.
- `geometricDiagonal_apply`, `adelicIso_geometricDiagonal`, `geometricDiagonal_extendSection`,
  `geometricDiagonal_geometricPoint`: `ψ` commutes with the diagonal map `X(F̄) → X(B)`;
  the diagonal image of `ψ(γ₀)` is `ψ_B(γ₀)`.
- `commute_iff`: if the scheme-theoretic centralizer of `γ₀` is represented by the inclusion of
  `T₀`, then on every test scheme `Z` with `a : Z → Spec F̄`, a point `y` of `G` commutes with
  `ψ_a(γ₀)` iff `y = ψ_a(w)` for a point `w` of `T₀`. `commute_geometricPoint_iff` and
  `commute_geometricPoint_iff_closure` are the cases `Z = Spec B` and `Z = Spec F̄`.
- `transport_apply`; monomorphism lemmas `mono_subgroupIntersectionSnd`, `mono_inclusion`,
  `mono_derivedInclusion`, `mono_d` (for a derived subgroup `d`), `isIso_covering`,
  `mono_covering`, `mono_scToG₀` (for simply connected derived group);
  `transport_injective` and `derivedImage_injective` (injectivity on `B`-points).

Proofs are direct: naturality of `ψ`, the representability hypothesis, and the fact that a
closed immersion and an isomorphism are monomorphisms.
