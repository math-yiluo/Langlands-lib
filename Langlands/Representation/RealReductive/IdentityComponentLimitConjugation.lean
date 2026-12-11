import Langlands.Representation.RealReductive.IdentityComponentDiscreteSeriesConjugation
import Langlands.Representation.RealReductive.TensoringImageTransport
import Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter

/-! # Limits of discrete series under ambient conjugation -/

noncomputable section

set_option autoImplicit false

open MeasureTheory UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] connectedComponentNormal

set_option allowUnsafeReducibility true in
attribute [local reducible] HilbertRepresentation.conjNormal

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "S" => R.identityComponent

/-- Pull back a function on the enveloping center by the inverse complex
adjoint action of an ambient element. -/
def identityComponentConjInfinitesimalCharacter (a : G) (χ : (S).envelopingCenter → ℂ) :
    (S).envelopingCenter → ℂ :=
  χ ∘ envelopingCenterEquiv (R.identityComponentComplexAdjoint a⁻¹)

private theorem identityComponentComplexAdjoint_inv_apply (a : G) (Y : (S).complexLieAlgebra) :
    R.identityComponentComplexAdjoint a⁻¹ (R.identityComponentComplexAdjoint a Y) = Y := by
  let e := R.identityComponentComplexLieEquiv
  apply e.injective
  change e (e.symm (R.complexAdjoint a⁻¹ (e (e.symm (R.complexAdjoint a (e Y)))))) = e Y
  rw [e.apply_symm_apply, e.apply_symm_apply]
  simpa only [inv_inv] using R.complexAdjoint_complexAdjoint_inv a⁻¹ (e Y)

private theorem rootSpace_compactPartInclusion_of_isCompactCartan
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (ht : (S).IsCompactCartan 𝔱) (α : 𝔱 →ₗ[ℝ] ℂ) :
    (S).rootSpace (𝔱 ⊓ (S).realKAlgebra) (α ∘ₗ (S).compactPartInclusion 𝔱) =
      (S).rootSpace 𝔱 α := by
  let q : 𝔱 →ₗ[ℝ] (𝔱 ⊓ (S).realKAlgebra : LieSubalgebra ℝ (S).lieAlgebra) :=
    (LieSubalgebra.inclusion (le_inf le_rfl ht.2)).toLinearMap
  ext Y
  rw [(S).mem_rootSpace, (S).mem_rootSpace]
  exact ⟨fun h X => h (q X), fun h X => h ((S).compactPartInclusion 𝔱 X)⟩

private theorem isInfinitesimalCharacterOfParameter_identityComponentConj (a : G)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (ha : a ∈ R.maximalCompact)
    (ht : (S).IsCompactCartan 𝔱) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : (S).IsPositiveSystem 𝔱 Δ)
    {lam : 𝔱 →ₗ[ℝ] ℂ} {χ : (S).envelopingCenter → ℂ}
    (hχ : (S).IsInfinitesimalCharacterOfParameter 𝔱
      ((fun α => α ∘ₗ (S).compactPartInclusion 𝔱) '' Δ) (lam ∘ₗ (S).compactPartInclusion 𝔱) 0 χ) :
    (S).IsInfinitesimalCharacterOfParameter (R.identityComponentConjCartan a 𝔱)
      ((fun α => α ∘ₗ (S).compactPartInclusion (R.identityComponentConjCartan a 𝔱)) ''
        (R.identityComponentCartanConjForms a 𝔱 '' Δ))
      (R.identityComponentCartanConjForms a 𝔱 lam ∘ₗ
        (S).compactPartInclusion (R.identityComponentConjCartan a 𝔱))
      0 (R.identityComponentConjInfinitesimalCharacter a χ) := by
  let T := R.identityComponentConjCartan a 𝔱
  let E := R.identityComponentCartanConjEquiv a 𝔱
  let F := R.identityComponentCartanConjForms a 𝔱
  let C := R.identityComponentComplexAdjoint a
  let Cinv := R.identityComponentComplexAdjoint a⁻¹
  let p := (S).compactPartInclusion 𝔱
  let p' := (S).compactPartInclusion T
  have ht' := R.isCompactCartan_identityComponentConjCartan a 𝔱 ha ht
  have hΔ' := R.isPositiveSystem_identityComponentCartanConjForms a 𝔱 hΔ
  obtain ⟨_, hχ'⟩ := (S).exists_infinitesimalCharacterOfCompactCartanParameter ht' hΔ' (F lam)
  obtain ⟨_, _, V, hV, hM, ρ, x, hx, hroot, hweight, _, hcentre⟩ := hχ
  let := hV
  let := hM
  let ρ' := ρ.comp Cinv.toLieHom
  refine ⟨ht'.isEllipticCartan, hχ'.2.1, V, hV, hM, ρ', x, hx, ?_, ?_, ?_, ?_⟩
  · intro β hβ Y hY
    obtain ⟨_, ⟨α, hα, rfl⟩, rfl⟩ := hβ
    rw [R.rootSpace_compactPartInclusion_of_isCompactCartan T ht'] at hY
    obtain ⟨Z, rfl⟩ := C.surjective Y
    have hZ := (R.identityComponentComplexAdjoint_mem_rootSpace_iff a 𝔱 α Z).mp hY
    change ρ (Cinv (C Z)) x = 0
    rw [R.identityComponentComplexAdjoint_inv_apply a Z]
    apply hroot (α ∘ₗ p) ⟨α, hα, rfl⟩ Z
    rwa [R.rootSpace_compactPartInclusion_of_isCompactCartan 𝔱 ht]
  · intro X'
    let X := E.symm (p' X')
    let X₀ : (𝔱 ⊓ (S).realKAlgebra : LieSubalgebra ℝ (S).lieAlgebra) :=
      ⟨(X : (S).lieAlgebra), X.property, ht.2 X.property⟩
    have hX' : E X = p' X' := E.apply_symm_apply _
    have hca : Cinv ((1 : ℂ) ⊗ₜ[ℝ] (X' : (S).lieAlgebra)) =
        (1 : ℂ) ⊗ₜ[ℝ] (X₀ : (S).lieAlgebra) := by
      change Cinv ((1 : ℂ) ⊗ₜ[ℝ] (p' X' : (S).lieAlgebra)) =
        (1 : ℂ) ⊗ₜ[ℝ] (X : (S).lieAlgebra)
      rw [← hX', R.coe_identityComponentCartanConjEquiv, ← R.identityComponentComplexAdjoint_tmul,
        R.identityComponentComplexAdjoint_inv_apply]
    have hp : Function.Surjective p := fun Y => ⟨⟨Y, Y.property, ht.2 Y.property⟩, rfl⟩
    have hp' : Function.Surjective p' := fun Y => ⟨⟨Y, Y.property, ht'.2 Y.property⟩, rfl⟩
    change ρ (Cinv ((1 : ℂ) ⊗ₜ[ℝ] (X' : (S).lieAlgebra))) x =
      (F lam (p' X') - rho ((fun α => α ∘ₗ p') '' (F '' Δ)) X') • x
    rw [hca, rho_image_comp_of_surjective p' hp' (F '' Δ), LinearMap.comp_apply,
      R.rho_identityComponentCartanConjForms, ← hX', R.identityComponentCartanConjForms_apply,
      R.identityComponentCartanConjForms_apply]
    have hwt := hweight X₀
    change ρ ((1 : ℂ) ⊗ₜ[ℝ] (X₀ : (S).lieAlgebra)) x =
      (lam (p X₀) - rho ((fun α => α ∘ₗ p) '' Δ) X₀) • x at hwt
    rw [rho_image_comp_of_surjective p hp Δ, LinearMap.comp_apply] at hwt
    exact hwt
  · intro X
    have hX : (X : (S).lieAlgebra) = 0 :=
      (Submodule.mem_bot ℝ).mp ((S).lieSplitComponent_eq_bot_of_isCompactCartan ht' ▸ X.property)
    simp [hX]
  · intro z
    change lift ℂ (ρ.comp Cinv.toLieHom) z x = χ (envelopingCenterEquiv Cinv z) • x
    rw [lift_comp_apply]
    exact hcentre (envelopingCenterEquiv Cinv z)

/-- Inverse compact conjugation of the Hilbert action carries a limit of
discrete series to the limit of the conjugate Cartan data. -/
theorem isLimitOfDiscreteSeries_identityComponentConj (k : R.maximalCompact)
    (𝔱 : LieSubalgebra ℝ (S).lieAlgebra) (h₀ : (S).zeroGroup = ⊤)
    {lam : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {δ : HilbertRepresentation.{v, w} H}
    (hδ : (S).IsLimitOfDiscreteSeries 𝔱 lam Δ δ) :
    (S).IsLimitOfDiscreteSeries (R.identityComponentConjCartan (k : G) 𝔱)
      (R.identityComponentCartanConjForms (k : G) 𝔱 lam)
      (R.identityComponentCartanConjForms (k : G) 𝔱 '' Δ) (δ.conjNormal (k : G)⁻¹) := by
  obtain ⟨ht, hHC, hΔ, hDom, mu, hMu, hMuDom, hReg, mS, bS, m, π, hπ, V, hV, hIrr, χ, hχ,
    ρδ, dδ, ρπ, dπ, ρV, dV, hHCδ, hHCπ, hHCV, ⟨f, hf, hw, hr⟩, hTensor⟩ := hδ
  let := mS
  let := bS
  let E := R.identityComponentCartanConjEquiv (k : G) 𝔱
  let F := R.identityComponentCartanConjForms (k : G) 𝔱
  let C := R.identityComponentComplexAdjoint (k : G)
  let Cinv := R.identityComponentComplexAdjoint (k : G)⁻¹
  let k' : R.maximalCompact := k⁻¹
  let eδ := R.harishChandraSpaceConjNormalEquiv δ k'
  let eπ := R.harishChandraSpaceConjNormalEquiv π k'
  let eV := R.harishChandraSpaceConjNormalEquiv V k'
  obtain ⟨ρδ', dδ', hHCδ', hδK, hδL⟩ := R.exists_harishChandraModuleOf_conjNormal δ k' hHCδ
  obtain ⟨ρπ', dπ', hHCπ', hπK, hπL⟩ := R.exists_harishChandraModuleOf_conjNormal π k' hHCπ
  obtain ⟨ρV', dV', hHCV', hVK, hVL⟩ := R.exists_harishChandraModuleOf_conjNormal V k' hHCV
  have hReg' := R.isRegularParameter_identityComponentCartanConjForms (k : G) 𝔱 k.property ht hReg
  have hπ' := R.isDiscreteSeriesOfParameter_identityComponentConj k 𝔱 h₀ hπ
  rw [map_add] at hReg' hπ'
  refine ⟨R.isCompactCartan_identityComponentConjCartan (k : G) 𝔱 k.property ht,
    R.isHarishChandraParameter_identityComponentCartanConjForms (k : G) 𝔱 k.property ht hHC,
    R.isPositiveSystem_identityComponentCartanConjForms (k : G) 𝔱 hΔ,
    R.isDominant_identityComponentCartanConjForms (k : G) 𝔱 k.property ht hDom,
    F mu, R.isAnalyticallyIntegral_identityComponentCartanConjForms (k : G) 𝔱 hMu,
    R.isDominant_identityComponentCartanConjForms (k : G) 𝔱 k.property ht hMuDom, hReg',
    mS, bS, m.map (R.identityComponentConjZeroGroup (k : G) h₀), π.conjNormal (k : G)⁻¹, hπ',
    V.conjNormal (k : G)⁻¹, hV, V.isIrreducible_conjNormal (k : G)⁻¹ hIrr,
    R.identityComponentConjInfinitesimalCharacter (k : G) χ,
    R.isInfinitesimalCharacterOfParameter_identityComponentConj (k : G) 𝔱 k.property ht hΔ hχ,
    ρδ', dδ', ρπ', dπ', ρV', dV', hHCδ', hHCπ', hHCV', ?_,
    hTensor.transport (R.identityComponentCompactConj k') Cinv eδ eπ eV hδK hπK hVK hδL hπL hVL⟩
  refine ⟨eV.symm f, ?_, ?_, ?_⟩
  · exact fun hz => hf (eV.symm.injective (hz.trans (map_zero eV.symm).symm))
  · intro X
    obtain ⟨Y, rfl⟩ := E.surjective X
    apply eV.injective
    change eV (dV' ((1 : ℂ) ⊗ₜ[ℝ] (E Y : (S).lieAlgebra)) (eV.symm f)) =
      eV ((-F mu (E Y)) • eV.symm f)
    rw [hVL, map_smul, eV.apply_symm_apply, R.identityComponentCartanConjForms_apply]
    change dV (Cinv ((1 : ℂ) ⊗ₜ[ℝ] (R.identityComponentAdjoint (k : G) Y))) f = (-mu Y) • f
    rw [← R.identityComponentComplexAdjoint_tmul, R.identityComponentComplexAdjoint_inv_apply]
    exact hw Y
  · intro β hβ Y hY
    obtain ⟨α, hα, rfl⟩ := hβ
    obtain ⟨Z, rfl⟩ := C.surjective Y
    change C Z ∈ (S).rootSpace (R.identityComponentConjCartan (k : G) 𝔱) (-F α) at hY
    have hZ := (R.identityComponentComplexAdjoint_mem_rootSpace_iff (k : G) 𝔱 (-α) Z).mp
      (by simpa only [map_neg] using hY)
    apply eV.injective
    change eV (dV' (C Z) (eV.symm f)) = eV 0
    rw [hVL, map_zero, eV.apply_symm_apply]
    change dV (Cinv (C Z)) f = 0
    rw [R.identityComponentComplexAdjoint_inv_apply]
    exact hr α hα Z hZ

/-- Every ambient conjugate of a nondegenerate limit on the full norm-one
identity component has nondegenerate limit data. -/
theorem exists_identityComponentCartanLimit_conjNormal (h₀ : (S).zeroGroup = ⊤)
    {𝔱 : LieSubalgebra ℝ (S).lieAlgebra} {lam : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    {δ : HilbertRepresentation.{v, w} H}
    (hδ : (S).IsLimitOfDiscreteSeries 𝔱 lam Δ δ)
    (hND : (S).IsNondegenerateParameter 𝔱 lam Δ) (g : G) :
    ∃ (s : LieSubalgebra ℝ (S).lieAlgebra) (lam' : s →ₗ[ℝ] ℂ) (Δ' : Set (s →ₗ[ℝ] ℂ)),
      (S).IsLimitOfDiscreteSeries s lam' Δ' (δ.conjNormal g) ∧ (S).IsNondegenerateParameter s lam' Δ' := by
  obtain ⟨k, hk⟩ := R.exists_equivalent_conjNormal_of_maximalCompact δ g
  let k' : R.maximalCompact := k⁻¹
  have hConj := R.isLimitOfDiscreteSeries_identityComponentConj k' 𝔱 h₀ hδ
  have hEq : (δ.conjNormal (k' : G)⁻¹).IsEquivalent (δ.conjNormal g) := by
    simpa only [Subgroup.coe_inv, inv_inv, k'] using hk
  exact ⟨_, _, _, (S).isLimitOfDiscreteSeries_of_equivalent hConj hEq,
    R.isNondegenerateParameter_identityComponentCartanConjForms (k' : G) 𝔱 k'.property hδ.1 hND⟩

end Langlands.RealReductive.RealReductiveGroup
