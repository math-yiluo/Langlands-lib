import Langlands.Representation.RealReductive.CompactCentreDerivedRestriction

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive.CompactCentreDerivedProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : CompactCentreDerivedProduct R)

/-- Inclusion of the derived group on the two zero-group slices. -/
def derivedSliceInclusion (d : P.derivedGroup.zeroGroup) : R.zeroGroup :=
  ⟨(d : commutator G), P.target_zeroGroup.symm ▸ Subgroup.mem_top _⟩

@[simp]
theorem coe_derivedSliceInclusion (d : P.derivedGroup.zeroGroup) :
    (P.derivedSliceInclusion d : G) = ((d : commutator G) : G) :=
  rfl

theorem continuous_derivedSliceInclusion : Continuous P.derivedSliceInclusion :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

@[simp]
theorem zeroGroupMultiplication_one (d : P.derivedGroup.zeroGroup) :
    P.zeroGroupMultiplication (d, 1) = P.derivedSliceInclusion d := by
  apply Subtype.ext
  simp

theorem isRegular_derivedSliceInclusion (d : P.derivedGroup.zeroGroup) :
    R.IsRegular (P.derivedSliceInclusion d : G) ↔ P.derivedGroup.IsRegular (d : commutator G) := by
  simpa only [derivedCentreMultiplication_apply, Subgroup.coe_one, mul_one,
    coe_derivedSliceInclusion] using P.regular_iff (d : commutator G) 1

private theorem complexInclusion_injective : Function.Injective P.complexInclusion := by
  apply Function.LeftInverse.injective (g := P.lieProjection.toLinearMap.baseChange ℂ)
  intro Y
  change (P.lieProjection.toLinearMap.baseChange ℂ ∘ₗ P.lieInclusion.toLinearMap.baseChange ℂ) Y = Y
  rw [← LinearMap.baseChange_comp]
  have h : P.lieProjection.toLinearMap ∘ₗ P.lieInclusion.toLinearMap =
      LinearMap.id := LinearMap.ext P.projection_inclusion
  rw [h, LinearMap.baseChange_id, LinearMap.id_apply]

namespace CartanData

variable {P} {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (C : P.CartanData 𝔱)
  (lam : 𝔱 →ₗ[ℝ] ℂ)

/-- Restriction of the compact-Cartan character formula. The value on each derived
regular element is taken at its image in the target. -/
theorem isDiscreteSeriesCharacterFormula_of_restriction
    {Θ : R.zeroGroup → ℂ} {ΘD : P.derivedGroup.zeroGroup → ℂ}
    (hΘ : R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ)
    (hres : ∀ d : P.derivedGroup.zeroGroup, P.derivedGroup.IsRegular (d : commutator G) →
      ΘD d = Θ (P.derivedSliceInclusion d)) :
    P.derivedGroup.IsDiscreteSeriesCharacterFormula C.cartan (lam.comp C.inclusion) ΘD := by
  obtain ⟨ξ, ε, ζ, hcont, hweyl, hroot, hformula⟩ := hΘ
  let Δ := P.derivedGroup.positiveRootsOfForm C.cartan (lam.comp C.inclusion)
  have hProj : C.projection.comp C.inclusion = LinearMap.id :=
    LinearMap.ext C.projection_leftInverse
  have hρ : (RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam)).comp C.inclusion =
      RealReductiveGroup.rho Δ := by
    rw [C.positiveRootsOfForm_eq_image, rho_image_comp_of_surjective _
      C.projection_leftInverse.surjective, LinearMap.comp_assoc, hProj, LinearMap.comp_id]
  refine ⟨fun w => (ξ (C.weylEquiv w)).comp C.cartanGroupInclusion, ε ∘ C.weylEquiv,
    fun α => (ζ (α.comp C.projection)).comp C.cartanGroupInclusion,
    fun w => (hcont _).comp C.continuous_cartanGroupInclusion, ?_, ?_, ?_⟩
  · intro n hn hn'
    simp only [Function.comp_apply, C.weylEquiv_mk]
    obtain ⟨hξ, hε⟩ := hweyl (C.normalizerInclusion n) (C.normalizer_preserves_cartan n).1
      (C.normalizer_preserves_cartan n).2
    refine ⟨?_, hε.trans (congrArg (fun x : ℝ => (x : ℂ)) (C.weyl_det n hn))⟩
    have h := C.isCharacterDifferential_comp hξ
    rw [LinearMap.sub_comp, C.weylAct_restrict n hn' lam, hρ] at h
    exact h
  · intro α hα b Y hY
    have hαG : α.comp C.projection ∈ R.positiveRootsOfForm 𝔱 lam := by
      rw [C.positiveRootsOfForm_eq_image]
      exact ⟨α, hα, rfl⟩
    have hmap := C.root_space_image (-α) (neg_ne_zero.mpr hα.1.1)
    rw [LinearMap.neg_comp] at hmap
    have hmem : P.complexInclusion Y ∈ R.rootSpace 𝔱 (-(α.comp C.projection)) := by
      rw [← hmap]
      exact Submodule.mem_map_of_mem hY
    have h := hroot (α.comp C.projection) hαG (C.cartanGroupInclusion b)
      (P.complexInclusion Y) hmem
    rw [C.cartanGroupInclusion_apply, C.adjoint_inclusion, ← map_smul] at h
    exact P.complexInclusion_injective h
  · intro d hd hreg
    let b : P.derivedGroup.compactCartanSubgroup C.cartan := ⟨d, hd⟩
    let g := P.derivedSliceInclusion d
    have hbG : (g : G) ∈ R.compactCartanSubgroup 𝔱 := by
      rw [show (g : G) = (C.cartanGroupInclusion b : G) from
        (C.cartanGroupInclusion_apply b).symm]
      exact (C.cartanGroupInclusion b).property
    have hb : (⟨g, hbG⟩ : R.compactCartanSubgroup 𝔱) = C.cartanGroupInclusion b :=
      Subtype.ext (C.cartanGroupInclusion_apply b).symm
    let F := LinearMap.lcomp ℂ ℂ C.projection
    have hF : Function.Injective F :=
      LinearMap.lcomp_injective_of_surjective C.projection C.projection_leftInverse.surjective
    have hinj : Function.Injective (fun α : C.cartan →ₗ[ℝ] ℂ => α.comp C.projection) := hF
    have h := hformula g hbG ((P.isRegular_derivedSliceInclusion d).mpr hreg)
    rw [hb, C.positiveRootsOfForm_eq_image, finprod_mem_image hinj.injOn,
      P.target_lieSplitComponent, finrank_bot, ← P.pSpace_equiv.finrank_eq,
      ← finsum_comp_equiv C.weylEquiv] at h
    rw [hres d hreg, P.derived_lieSplitComponent, finrank_bot]
    exact h

end CartanData

end Langlands.RealReductive.CompactCentreDerivedProduct
