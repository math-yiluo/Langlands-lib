import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesRealization
import Langlands.Representation.RealReductive.CompactCentreEnvelopingProjection
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof

/-! # Infinitesimal characters in a compact central product -/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped TensorProduct
open UniversalEnvelopingAlgebra

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private def compactPartEquiv (h𝔱 : R.IsCompactCartan 𝔱) :
    (𝔱 ⊓ R.realKAlgebra : LieSubalgebra ℝ R.lieAlgebra) ≃ₗ[ℝ] 𝔱 :=
  LinearEquiv.ofBijective (R.compactPartInclusion 𝔱)
    ⟨fun _ _ h => Subtype.ext (congrArg (fun X : 𝔱 => (X : R.lieAlgebra)) h),
      fun X => ⟨⟨X, X.property, h𝔱.2 X.property⟩, rfl⟩⟩

private theorem rootSpace_compactPart (h𝔱 : R.IsCompactCartan 𝔱) (α : 𝔱 →ₗ[ℝ] ℂ) :
    R.rootSpace (𝔱 ⊓ R.realKAlgebra) (α.comp (R.compactPartInclusion 𝔱)) =
      R.rootSpace 𝔱 α := by
  ext Y
  simp only [RealReductiveGroup.mem_rootSpace]
  exact ⟨fun hY X => by
    obtain ⟨X', rfl⟩ := (compactPartEquiv h𝔱).surjective X
    exact hY X', fun hY X => hY (R.compactPartInclusion 𝔱 X)⟩

private theorem isPositiveSystem_compactPart (h𝔱 : R.IsCompactCartan 𝔱)
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    R.IsPositiveSystem (𝔱 ⊓ R.realKAlgebra) ((· ∘ₗ R.compactPartInclusion 𝔱) '' Δ) := by
  obtain ⟨X, hX, rfl⟩ := hΔ
  let e := compactPartEquiv h𝔱
  have hι : R.compactPartInclusion 𝔱 (e.symm X) = X := e.apply_symm_apply X
  have hComp : Function.Injective (fun α : 𝔱 →ₗ[ℝ] ℂ => α.comp (R.compactPartInclusion 𝔱)) := by
    intro α β h
    ext X
    obtain ⟨Y, hY⟩ := e.surjective X
    change R.compactPartInclusion 𝔱 Y = X at hY
    rw [← hY]
    exact DFunLike.congr_fun h Y
  have hRoot (α : 𝔱 →ₗ[ℝ] ℂ) :
      R.IsRoot (𝔱 ⊓ R.realKAlgebra) (α.comp (R.compactPartInclusion 𝔱)) ↔ R.IsRoot 𝔱 α := by
    rw [RealReductiveGroup.IsRoot, RealReductiveGroup.IsRoot, rootSpace_compactPart h𝔱]
    change (α.comp (R.compactPartInclusion 𝔱) ≠
      (0 : 𝔱 →ₗ[ℝ] ℂ).comp (R.compactPartInclusion 𝔱) ∧ _) ↔ _
    rw [hComp.ne_iff]
  have hRep (α : (𝔱 ⊓ R.realKAlgebra : LieSubalgebra ℝ R.lieAlgebra) →ₗ[ℝ] ℂ) :
      α = (α.comp e.symm.toLinearMap).comp (R.compactPartInclusion 𝔱) := by
    ext Y
    exact (congrArg α (e.symm_apply_apply Y)).symm
  refine ⟨e.symm X, ?_, ?_⟩
  · intro α hα
    rw [hRep α] at hα ⊢
    simpa only [LinearMap.comp_apply, hι] using hX _ ((hRoot _).mp hα)
  · ext α
    constructor
    · rintro ⟨β, hβ, rfl⟩
      refine ⟨(hRoot β).mpr hβ.1, ?_⟩
      simpa only [LinearMap.comp_apply, hι] using hβ.2
    · intro hα
      have h := hRep α
      rw [h] at hα
      refine ⟨α.comp e.symm.toLinearMap, ⟨(hRoot _).mp hα.1, ?_⟩, h.symm⟩
      simpa only [LinearMap.comp_apply, hι] using hα.2

namespace CompactCentreDerivedProduct.CartanData

variable {P : CompactCentreDerivedProduct R} (C : P.CartanData 𝔱)

local notation "D" => P.derivedGroup
local notation "𝔷" => LieAlgebra.center ℝ R.lieAlgebra
local notation "𝔡" => P.derivedGroup.complexLieAlgebra

private theorem lieCentreProjection_eq (X : 𝔱) :
    P.lieCentreProjection (X : R.lieAlgebra) = C.centralProjection X := by
  apply Subtype.ext
  change (X : R.lieAlgebra) - P.lieInclusion (P.lieProjection X) =
    (X : R.lieAlgebra) - (C.inclusion (C.projection X) : R.lieAlgebra)
  rw [C.inclusion_apply, C.projection_apply]

private theorem centralWeight_apply (h𝔱 : R.IsCompactCartan 𝔱) (lam : 𝔱 →ₗ[ℝ] ℂ)
    (X : 𝔱) :
    (lam.comp (centreCartanLieInclusion h𝔱)) (P.lieCentreProjection X) =
      C.centralCartanForm lam X := by
  rw [C.lieCentreProjection_eq, C.centralCartanForm_apply]
  apply congrArg lam
  rfl

include C in
private theorem envelopingAction_eq (h𝔱 : R.IsCompactCartan 𝔱) (lam : 𝔱 →ₗ[ℝ] ℂ)
    {π : HilbertRepresentation.{v, w} G}
    (hZ : Subgroup.center G ≤ R.compactCartanSubgroup 𝔱)
    {ξ : R.compactCartanSubgroup 𝔱 →* ℂˣ}
    (hξ : R.IsCharacterDifferential 𝔱 ξ
      (lam - RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam)))
    (hχ : ∀ (z : centreIdentityComponent G) (x : π.Space),
      π.action (z : G) x = (restrictCartanCharacterToCentre hZ ξ z : ℂ) • x)
    (hunit : IsUnitaryOnZeroGroup R π) (hirr : π.IsIrreducible)
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
    {ρD : Representation ℂ P.derivedGroup.maximalCompact
      (harishChandraSpace P.derivedGroup (π.restrict (commutator G)).toFrechet)}
    {dσ : 𝔡 →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace P.derivedGroup
      (π.restrict (commutator G)).toFrechet)}
    (hG : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (hD : IsHarishChandraModuleOf (D) (π.restrict (commutator G)).toFrechet ρD dσ) :
    Archimedean.envelopingAction dπ =
      (((P.harishChandraSpaceEquiv hχ hunit hirr).conjAlgEquiv ℂ).toAlgHom.comp
        (Archimedean.envelopingAction dσ)).comp
        (P.shiftedEnvelopingProjection (lam.comp (centreCartanLieInclusion h𝔱))) := by
  let e := P.harishChandraSpaceEquiv hχ hunit hirr
  let η := lam.comp (centreCartanLieInclusion h𝔱)
  let F := ((e.conjAlgEquiv ℂ).toAlgHom.comp (Archimedean.envelopingAction dσ)).comp
    (P.shiftedEnvelopingProjection η)
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro Y
  change (UniversalEnvelopingAlgebra.lift ℂ dπ) (ι ℂ Y) = F (ι ℂ Y)
  rw [lift_ι_apply]
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  have hReal (X : R.lieAlgebra) :
      dπ ((1 : ℂ) ⊗ₜ[ℝ] X) (e x) = F (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)) (e x) := by
    let Xc := centreCartanLieInclusion h𝔱 (P.lieCentreProjection X)
    have hc : (Xc : R.lieAlgebra) ∈ 𝔷 := (P.lieCentreProjection X).property
    have hproj := C.projection_eq_zero_of_mem_center Xc hc
    have hCentre := C.harishChandraSpaceEquiv_cartan lam hZ hξ hχ hunit hirr hG hD Xc x
    have hWeight : C.centralCartanForm lam Xc = η (P.lieCentreProjection X) := by
      rw [C.centralCartanForm_apply, hproj, map_zero, sub_zero]
      rfl
    rw [hproj, hWeight] at hCentre
    have hDerived := P.harishChandraSpaceEquiv_intertwines hχ hunit hirr hG hD
      ((1 : ℂ) ⊗ₜ[ℝ] P.lieProjection X) x
    rw [P.complexInclusion_tmul] at hDerived
    have hsplit : X = P.lieInclusion (P.lieProjection X) + (Xc : R.lieAlgebra) := by
      change X = P.lieInclusion (P.lieProjection X) + (X - P.lieInclusion (P.lieProjection X))
      abel
    calc
      _ = dπ ((1 : ℂ) ⊗ₜ[ℝ] P.lieInclusion (P.lieProjection X)) (e x) +
            dπ ((1 : ℂ) ⊗ₜ[ℝ] (Xc : R.lieAlgebra)) (e x) := by
        nth_rw 1 [hsplit]
        rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply]
      _ = e (dσ ((1 : ℂ) ⊗ₜ[ℝ] P.lieProjection X) x) +
            η (P.lieCentreProjection X) • e x := by
        rw [hDerived, hCentre]
        simp only [show ((0 : C.cartan) : (D).lieAlgebra) = 0 from rfl, TensorProduct.tmul_zero, map_zero,
          LinearMap.zero_apply, zero_add]
        rfl
      _ = F (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X)) (e x) := by
        dsimp only [F, AlgHom.comp_apply]
        rw [P.shiftedEnvelopingProjection_tmul, one_smul, map_add, lift_ι_apply,
          AlgHom.commutes, AlgEquiv.toAlgHom_apply, LinearEquiv.conjAlgEquiv_apply]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply,
          LinearMap.add_apply, Module.algebraMap_end_apply, map_add, map_smul]
  induction Y using TensorProduct.inductionOn with
  | tmul a X =>
      have ha : (a ⊗ₜ[ℝ] X : R.complexLieAlgebra) = a • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ha, map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hReal]
  | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂]

private theorem infinitesimalCharacter_pullback (h𝔱 : R.IsCompactCartan 𝔱)
    {lam : 𝔱 →ₗ[ℝ] ℂ}
    (hΔ : R.IsPositiveSystem 𝔱 (R.positiveRootsOfForm 𝔱 lam))
    {χD : (D).envelopingCenter →ₐ[ℂ] ℂ}
    (hχD : (D).IsInfinitesimalCharacterOfParameter C.cartan
      ((· ∘ₗ (D).compactPartInclusion C.cartan) '' (D).positiveRootsOfForm C.cartan
        (lam.comp C.inclusion))
      ((lam.comp C.inclusion) ∘ₗ (D).compactPartInclusion C.cartan) 0 χD) :
    R.IsInfinitesimalCharacterOfParameter 𝔱
      ((· ∘ₗ R.compactPartInclusion 𝔱) '' R.positiveRootsOfForm 𝔱 lam)
      (lam ∘ₗ R.compactPartInclusion 𝔱) 0
      (χD.comp (P.shiftedEnvelopingCentreProjection (lam.comp (centreCartanLieInclusion h𝔱)))) := by
  obtain ⟨_, _, W, _, _, ρD, w, hw, hRoot, hCartan, _, hCentral⟩ := hχD
  let η := lam.comp (centreCartanLieInclusion h𝔱)
  let F := (lift ℂ ρD).comp (P.shiftedEnvelopingProjection η)
  let ρ := (lift ℂ).symm F
  refine ⟨h𝔱.isEllipticCartan, isPositiveSystem_compactPart h𝔱 hΔ, W, _, _, ρ, w, hw,
    ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨β, hβ, rfl⟩ Y hY
    rw [C.positiveRootsOfForm_eq_image lam] at hβ
    obtain ⟨α, hα, rfl⟩ := hβ
    rw [rootSpace_compactPart h𝔱, ← C.root_space_image α hα.1.1] at hY
    obtain ⟨Y', hY', rfl⟩ := hY
    change (lift ℂ ρD) (P.shiftedEnvelopingProjection η (ι ℂ (P.complexInclusion Y'))) w = 0
    rw [P.shiftedEnvelopingProjection_complexInclusion, lift_ι_apply]
    exact hRoot _ ⟨α, hα, rfl⟩ Y' ((rootSpace_compactPart C.cartan_compact α).symm ▸ hY')
  · intro X
    let X₀ := R.compactPartInclusion 𝔱 X
    let Y := (compactPartEquiv C.cartan_compact).symm (C.projection X₀)
    have hY : (D).compactPartInclusion C.cartan Y = C.projection X₀ :=
      (compactPartEquiv C.cartan_compact).apply_symm_apply _
    have hproj : P.lieProjection (X : R.lieAlgebra) = (Y : (D).lieAlgebra) := by
      change P.lieProjection (X₀ : R.lieAlgebra) =
        ((D).compactPartInclusion C.cartan Y : (D).lieAlgebra)
      rw [hY, C.projection_apply]
    change F (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))) w = _
    dsimp only [F, AlgHom.comp_apply]
    rw [P.shiftedEnvelopingProjection_tmul, one_smul, map_add, lift_ι_apply, AlgHom.commutes,
      LinearMap.add_apply, Module.algebraMap_end_apply, hproj, hCartan Y]
    change _ + η (P.lieCentreProjection X₀) • w = _
    rw [show η (P.lieCentreProjection X₀) = C.centralCartanForm lam X₀ from
      C.centralWeight_apply h𝔱 lam X₀, ← add_smul]
    congr 1
    rw [rho_image_comp_of_surjective ((D).compactPartInclusion C.cartan)
        (compactPartEquiv C.cartan_compact).surjective,
      rho_image_comp_of_surjective (R.compactPartInclusion 𝔱) (compactPartEquiv h𝔱).surjective,
      C.positiveRootsOfForm_eq_image lam,
      rho_image_comp_of_surjective C.projection C.projection_leftInverse.surjective]
    simp only [LinearMap.comp_apply, hY, centralCartanForm, LinearMap.sub_apply]
    abel
  · rintro ⟨X, hX⟩
    rw [LinearMap.zero_apply, zero_smul]
    change ρ ((1 : ℂ) ⊗ₜ[ℝ] X) w = 0
    rw [P.target_lieSplitComponent] at hX
    simp [(Submodule.mem_bot ℝ).mp hX]
  · intro z
    rw [(lift ℂ).apply_symm_apply F]
    exact hCentral (P.shiftedEnvelopingCentreProjection η z)

include C in
/-- The infinitesimal character on the compact central product is obtained from the
derived infinitesimal character by evaluating the Lie centre at the parameter. -/
theorem discreteSeries_infinitesimalCharacter
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    [MeasurableSpace (D).zeroGroup] [BorelSpace (D).zeroGroup]
    [MeasurableSpace (centreIdentityComponent G)] [BorelSpace (centreIdentityComponent G)]
    {μ : Measure R.zeroGroup} {m : Measure (D).zeroGroup} [m.IsHaarMeasure]
    {τ : Measure (centreIdentityComponent G)} [τ.IsHaarMeasure] [IsProbabilityMeasure τ]
    (hSemi : SemisimpleDiscreteSeriesParametrizationStatement.{u, v, w} D)
    (hμ : (m.prod τ).map P.zeroGroupMultiplication = μ)
    (hZ : Subgroup.center G ≤ R.compactCartanSubgroup 𝔱)
    {lam : 𝔱 →ₗ[ℝ] ℂ} {π : HilbertRepresentation.{v, w} G}
    (hπ : R.IsDiscreteSeriesOfParameter 𝔱 lam μ π)
    {ξ : R.compactCartanSubgroup 𝔱 →* ℂˣ} (hξcont : Continuous ξ)
    (hξ : R.IsCharacterDifferential 𝔱 ξ
      (lam - RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam)))
    (hχ : ∀ (z : centreIdentityComponent G) (x : π.Space),
      π.action (z : G) x = (restrictCartanCharacterToCentre hZ ξ z : ℂ) • x) :
    let ρ := harishChandraKAction R π.toFrechet
    let dπ := harishChandraLieAction R π.toFrechet
    ∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
      IsHarishChandraModuleOf R π.toFrechet ρ dπ ∧
      R.IsInfinitesimalCharacterOfParameter 𝔱
        ((· ∘ₗ R.compactPartInclusion 𝔱) '' R.positiveRootsOfForm 𝔱 lam)
        (lam ∘ₗ R.compactPartInclusion 𝔱) 0 χ ∧
      ∀ z : R.envelopingCenter, Archimedean.envelopingAction dπ z =
        algebraMap ℂ (Module.End ℂ (harishChandraSpace R π.toFrechet)) (χ z) := by
  let σ := π.restrict (commutator G)
  have hσ := C.isDiscreteSeriesOfParameter_restrict (m := m) (τ := τ) hμ
    (continuous_restrictCartanCharacterToCentre hZ hξcont) hχ hπ
  have hD := hSemi P.derived_connected P.derived_semisimple P.derived_finite_center
    m inferInstance C.cartan C.cartan_compact
  obtain ⟨ρD, dσ, χD, hHD, hχD, hActD⟩ := hD.2.2.2.1 (lam.comp C.inclusion) σ hσ
  obtain ⟨h𝔱, _, hReg, _, hirr, ⟨hunit, _⟩, _⟩ := hπ
  let η := lam.comp (centreCartanLieInclusion h𝔱)
  have hG := isHarishChandraModuleOf_harishChandra R π.toFrechet
  have hΔ := (compactCartanCharacterData R 𝔱 h𝔱).2.2.2.1 lam hReg
  refine ⟨χD.comp (P.shiftedEnvelopingCentreProjection η), hG,
    C.infinitesimalCharacter_pullback h𝔱 hΔ hχD, ?_⟩
  intro z
  rw [C.envelopingAction_eq h𝔱 lam hZ hξ hχ hunit hirr hG hHD]
  dsimp only [AlgHom.comp_apply]
  change ((P.harishChandraSpaceEquiv hχ hunit hirr).conjAlgEquiv ℂ).toAlgHom
    (Archimedean.envelopingAction dσ (P.shiftedEnvelopingCentreProjection η z)) = _
  rw [hActD, AlgHom.commutes]

end CompactCentreDerivedProduct.CartanData

end Langlands.RealReductive
