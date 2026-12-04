import Langlands.Representation.Clifford.RestrictedImageSpan
import Langlands.Representation.Jacquet.Localization

/-!
# Coinvariant eigenvalues through a homomorphism with a complementary subgroup

Let `ι : L →* G` be a homomorphism and `M ≤ G` a subgroup with `G = M · ι(L)`. If `ρ` is an
irreducible representation of `G` and `f : σ → ρ ∘ ι` is a nonzero intertwiner, then the
`M`-translates of the image of `f` span `ρ`. Consequently, if `M` normalizes a subgroup `U`,
`ι` carries a subgroup `U₂` into `U`, and `ι z` commutes with `M`, then a scalar action of `z`
on the `U₂`-coinvariants of `σ` forces the same scalar action of `ι z` on the `U`-coinvariants
of `ρ`.
-/

namespace Langlands.FiniteIndexRestriction

open Representation

universe uk uG uL uV uW

variable {k : Type uk} [Field k] {G : Type uG} [Group G] {L : Type uL} [Group L]
  {V : Type uV} {W : Type uW} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k L W}

/-- If `G = M · ι(L)` and `ρ` is irreducible, then the `M`-translates of the image of a nonzero
intertwiner `σ → ρ ∘ ι` span the whole representation space. -/
theorem span_translate_range_hom_eq_top (hρ : ρ.IsIrreducible) (ι : L →* G) (M : Subgroup G)
    (hfactor : ∀ g : G, ∃ (m : M) (l : L), g = m.val * ι l)
    (f : IntertwiningMap σ (ρ.comp ι)) (hf : f ≠ 0) :
    Submodule.span k (Set.range fun p : M × W => ρ p.1 (f p.2)) = ⊤ := by
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra! h
    apply hf
    ext w
    exact h w
  apply top_unique
  rw [← span_orbit_eq_top ρ hρ hw]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨m, l, rfl⟩ := hfactor g
  apply Submodule.subset_span
  refine ⟨(m, σ l w), ?_⟩
  change ρ m (f (σ l w)) = ρ (m.val * ι l) (f w)
  rw [map_mul, Module.End.mul_apply]
  exact congrArg (ρ m) (LinearMap.congr_fun (f.isIntertwining' l) w)

/-- An intertwiner `σ → ρ ∘ ι` carries the `U₂`-coinvariant relations of `σ` into the
`U`-coinvariant relations of `ρ` when `ι` maps `U₂` into `U`. -/
theorem relations_le_comap_of_hom (ι : L →* G) (U : Subgroup G) (U₂ : Subgroup L)
    (hU : U₂ ≤ U.comap ι) (f : IntertwiningMap σ (ρ.comp ι)) :
    Jacquet.Localization.relations σ U₂ 1 ≤
      (Jacquet.Localization.relations ρ U 1).comap f.toLinearMap := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨u, w⟩, rfl⟩
  have h := Jacquet.Localization.sub_mem_relations ρ U 1 ⟨ι u, hU u.property⟩ (f w)
  have hf : f.toLinearMap (σ u w) = ρ (ι u) (f w) := LinearMap.congr_fun (f.isIntertwining' u) w
  change f.toLinearMap (σ u w - ((1 : U₂ →* kˣ) u : k) • w) ∈
    Jacquet.Localization.relations ρ U 1
  rw [map_sub, map_smul, hf]
  simpa using h

/-- Let `G = M · ι(L)` with `ρ` irreducible, `M` normalizing `U`, `ι(U₂) ≤ U`, and `ι z`
commuting with `M`. If a nonzero intertwiner `σ → ρ ∘ ι` exists and `z` acts by the scalar `c`
on the `U₂`-coinvariants of `σ`, then `ι z` acts by `c` on the `U`-coinvariants of `ρ`. -/
theorem sub_smul_mem_relations_of_hom (hρ : ρ.IsIrreducible) (ι : L →* G) (M : Subgroup G)
    (hfactor : ∀ g : G, ∃ (m : M) (l : L), g = m.val * ι l)
    (U : Subgroup G) (hMU : M ≤ Subgroup.normalizer U) (U₂ : Subgroup L)
    (hU : U₂ ≤ U.comap ι) (z : L) (hz : ∀ m : M, ι z * m = m * ι z)
    (f : IntertwiningMap σ (ρ.comp ι)) (hf : f ≠ 0) (c : k)
    (hc : ∀ w, σ z w - c • w ∈ Jacquet.Localization.relations σ U₂ 1) (v : V) :
    ρ (ι z) v - c • v ∈ Jacquet.Localization.relations ρ U 1 := by
  let T : Submodule k V :=
    (Jacquet.Localization.relations ρ U 1).comap (ρ (ι z) - c • LinearMap.id)
  have hle : Submodule.span k (Set.range fun p : M × W => ρ p.1 (f p.2)) ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨m, w⟩, rfl⟩
    change ρ (ι z) (ρ m (f w)) - c • ρ m (f w) ∈ Jacquet.Localization.relations ρ U 1
    have hcomm : ρ (ι z) (ρ m (f w)) = ρ m (ρ (ι z) (f w)) := by
      rw [← Module.End.mul_apply, ← map_mul, hz m, map_mul, Module.End.mul_apply]
    have hfz : ρ (ι z) (f w) = f.toLinearMap (σ z w) :=
      (LinearMap.congr_fun (f.isIntertwining' z) w).symm
    have h1 : ρ (ι z) (ρ m (f w)) - c • ρ m (f w) = ρ m (f.toLinearMap (σ z w - c • w)) := by
      rw [hcomm, hfz, map_sub, map_smul, map_sub, map_smul]
      rfl
    rw [h1]
    exact Jacquet.Localization.relations_stable ρ U 1 M hMU
      (Jacquet.Localization.isInvariant_one U M hMU) m
      (relations_le_comap_of_hom ι U U₂ hU f (hc w))
  rw [span_translate_range_hom_eq_top hρ ι M hfactor f hf, top_le_iff] at hle
  have hv : v ∈ T := hle ▸ Submodule.mem_top
  exact hv

end Langlands.FiniteIndexRestriction
