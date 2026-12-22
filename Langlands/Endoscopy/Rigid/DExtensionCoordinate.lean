import Langlands.Endoscopy.Rigid.Isocrystal

/-! # Finite level coordinates for an extension with a continuous section -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.DExtension

universe u
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  (E : DExtension F K)

theorem proj_incl (x : DPoints F K) : E.proj (E.incl x) = 1 := by
  change E.incl x ∈ E.proj.ker
  rw [← E.range_incl]
  exact ⟨x, rfl⟩

/-- Continuous kernel coordinate relative to a section, without normalizing the section at one. -/
theorem exists_coordinate (he : Topology.IsEmbedding E.incl)
    (s : (K ≃ₐ[F] K) → E.carrier) (hs : Continuous s) (hp : ∀ σ, E.proj (s σ) = σ) :
    ∃ r : E.carrier → DPoints F K, Continuous r ∧
      (∀ w, E.incl (r w) = w * (s (E.proj w))⁻¹) ∧
      ∀ N : OpenNormalSubgroup (K ≃ₐ[F] K), IsLocallyConstant (fun w => (r w).val N) := by
  have hex (w : E.carrier) : ∃ x, E.incl x = w * (s (E.proj w))⁻¹ := by
    change w * (s (E.proj w))⁻¹ ∈ E.incl.range
    rw [E.range_incl, MonoidHom.mem_ker, map_mul, map_inv, hp, mul_inv_cancel]
  choose r hr using hex
  have hc : Continuous r := by
    rw [he.continuous_iff, show E.incl ∘ r = fun w => w * (s (E.proj w))⁻¹ from funext hr]
    exact continuous_id.mul (hs.comp E.continuous_proj).inv
  refine ⟨r, hc, hr, fun N => ?_⟩
  let : TopologicalSpace Kˣ := ⊥
  let : DiscreteTopology Kˣ := ⟨rfl⟩
  exact (IsLocallyConstant.iff_continuous _).mpr
    ((continuous_apply N).comp (continuous_subtype_val.comp hc))

end Langlands.Endoscopy.Rigid.DExtension
