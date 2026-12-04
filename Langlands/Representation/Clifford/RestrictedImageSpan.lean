import Langlands.Representation.Category.FiniteIndexRestriction

/-! # Spanning by the translates of a restricted intertwiner -/

namespace Langlands.FiniteIndexRestriction

open Representation

universe uk uG uV uW

variable {k : Type uk} [Field k] {G : Type uG} [Group G]
  {V : Type uV} {W : Type uW} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {H M : Subgroup G} {σ : Representation k H W}

/-- If the group is the product of `M` and `H`, then the translates under
`M` of the nonzero image of an `H`-intertwiner span an irreducible ambient
representation. -/
theorem span_subgroup_translate_range_eq_top (hρ : ρ.IsIrreducible)
    (hfactor : ∀ g : G, ∃ (m : M) (h : H), g = m.val * h.val)
    (f : IntertwiningMap σ (ρ.comp H.subtype)) (hf : f ≠ 0) :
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
  obtain ⟨m, h, rfl⟩ := hfactor g
  apply Submodule.subset_span
  refine ⟨(m, σ h w), ?_⟩
  change ρ m (f (σ h w)) = ρ (m.val * h.val) (f w)
  rw [map_mul, Module.End.mul_apply]
  exact congrArg (ρ m) (LinearMap.congr_fun (f.isIntertwining' h) w)

/-- A nonzero map whose kernel is `M`-invariant cannot kill an entire
nonzero restricted image in that factorization. -/
theorem comp_ne_zero_of_subgroup_translate_range
    {X : Type*} [AddCommGroup X] [Module k X]
    (hρ : ρ.IsIrreducible)
    (hfactor : ∀ g : G, ∃ (m : M) (h : H), g = m.val * h.val)
    (f : IntertwiningMap σ (ρ.comp H.subtype)) (hf : f ≠ 0)
    (q : V →ₗ[k] X) (hq : q ≠ 0) (hker : ∀ (m : M) (v : V), q v = 0 → q (ρ m v) = 0) :
    q.comp f.toLinearMap ≠ 0 := by
  intro h
  have hspan : Submodule.span k (Set.range fun p : M × W => ρ p.1 (f p.2)) ≤ q.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨m, w⟩, rfl⟩
    apply hker
    exact LinearMap.congr_fun h w
  rw [span_subgroup_translate_range_eq_top hρ hfactor f hf, top_le_iff] at hspan
  exact hq (LinearMap.ker_eq_top.mp hspan)

end Langlands.FiniteIndexRestriction
