import Langlands.Representation.RealReductive.LimitOfDiscreteSeries
import Langlands.Representation.RealReductive.RegularCharacterInnerConjugation
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant
import Langlands.Representation.RealReductive.Vogan.ThetaParabolic

/-! # Conjugation of the data of a limit of discrete series -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct
open UniversalEnvelopingAlgebra

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)
  {𝔱 𝔱' : LieSubalgebra ℝ R.lieAlgebra}
  {k : G} (h : R.conjSubalgebra k 𝔱 = 𝔱')

local notation "E" => R.cartanConjLieEquiv h
local notation "F" => R.cartanConjForms h

private theorem complexAdjoint_inv_complexAdjoint (a : G) (X : R.complexLieAlgebra) :
    R.complexAdjoint a⁻¹ (R.complexAdjoint a X) = X := by
  simpa only [inv_inv] using R.complexAdjoint_complexAdjoint_inv a⁻¹ X

private theorem complexAdjoint_inv_cartanConj_tmul (X : 𝔱) :
    R.complexAdjoint k⁻¹ ((1 : ℂ) ⊗ₜ[ℝ] (E X : R.lieAlgebra)) =
      (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra) := by
  rw [coe_cartanConjLieEquiv, ← complexAdjoint_tmul, R.complexAdjoint_inv_complexAdjoint]

private theorem lift_comp_complexAdjoint {V : Type w} [AddCommGroup V] [Module ℂ V]
    (ρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (a : G) :
    lift ℂ (ρ.comp (R.complexAdjoint a).toLieHom) =
      (lift ℂ ρ).comp (R.envelopingAdjoint a).toAlgHom := by
  apply envelopingAlgHom_ext
  intro X
  simp only [lift_ι_apply, LieHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    envelopingAdjoint_ι, LieEquiv.coe_toLieHom]

/-- In an inner-type group, conjugating the compact Cartan and its parameter
preserves the infinitesimal character. -/
theorem isInfinitesimalCharacterOfParameter_cartanConj
    (hR : R.IsInnerType) (h𝔱 : R.IsCompactCartan 𝔱) (h𝔱' : R.IsCompactCartan 𝔱')
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {lam : 𝔱 →ₗ[ℝ] ℂ} {χ : R.envelopingCenter → ℂ}
    (hχ : R.IsInfinitesimalCharacterOfParameter 𝔱
      ((fun α => α ∘ₗ R.compactPartInclusion 𝔱) '' Δ) (lam ∘ₗ R.compactPartInclusion 𝔱) 0 χ) :
    R.IsInfinitesimalCharacterOfParameter 𝔱'
      ((fun α => α ∘ₗ R.compactPartInclusion 𝔱') '' (F '' Δ))
      (F lam ∘ₗ R.compactPartInclusion 𝔱') 0 χ := by
  obtain ⟨_, hΔ, V, hV, hM, ρ, x, hx, hroot, hweight, hsplit, hcentre⟩ := hχ
  let := hV
  let := hM
  have hi : R.conjSubalgebra k (𝔱 ⊓ R.realKAlgebra) = 𝔱' ⊓ R.realKAlgebra := by
    simpa only [inf_eq_left.mpr h𝔱.2, inf_eq_left.mpr h𝔱'.2] using h
  let e := R.cartanConjLieEquiv hi
  let f := R.cartanConjForms hi
  let j := R.compactPartInclusion 𝔱
  let j' := R.compactPartInclusion 𝔱'
  let Δ₀ := (fun α => α ∘ₗ j) '' Δ
  have hform (α : 𝔱 →ₗ[ℝ] ℂ) : f (α ∘ₗ j) = F α ∘ₗ j' := by
    ext X
    have he : j (e.symm X) = (E).symm (j' X) := by
      apply Subtype.ext
      change (e.symm X : R.lieAlgebra) = ((E).symm (j' X) : R.lieAlgebra)
      simp only [e, coe_cartanConjLieEquiv_symm]
      rfl
    change α (j (e.symm X)) = α ((E).symm (j' X))
    rw [he]
  have hsets : (fun α => α ∘ₗ j') '' (F '' Δ) = f '' Δ₀ := by
    rw [Set.image_image, show Δ₀ = (fun α => α ∘ₗ j) '' Δ from rfl, Set.image_image]
    exact congrArg (fun p => p '' Δ) (funext fun α => (hform α).symm)
  change R.IsInfinitesimalCharacterOfParameter 𝔱' ((fun α => α ∘ₗ j') '' (F '' Δ))
    (F lam ∘ₗ j') 0 χ
  rw [hsets, ← hform]
  let ρ' := ρ.comp (R.complexAdjoint k⁻¹).toLieHom
  refine ⟨h𝔱'.isEllipticCartan, R.isPositiveSystem_cartanConjForms hi hΔ,
    V, hV, hM, ρ', x, hx, ?_, ?_, ?_, ?_⟩
  · intro β hβ Y hY
    obtain ⟨α, hα, rfl⟩ := hβ
    obtain ⟨Z, hZ⟩ := (R.complexAdjoint k).surjective Y
    rw [← hZ] at hY ⊢
    change R.complexAdjoint k Z ∈ R.rootSpace (𝔱' ⊓ R.realKAlgebra) (f α) at hY
    change ρ (R.complexAdjoint k⁻¹ (R.complexAdjoint k Z)) x = 0
    rw [R.complexAdjoint_inv_complexAdjoint]
    exact hroot α hα Z ((R.complexAdjoint_mem_rootSpace_conj_iff hi α Z).mp hY)
  · intro X
    obtain ⟨X₀, he⟩ := e.surjective X
    rw [← he]
    change ρ (R.complexAdjoint k⁻¹ ((1 : ℂ) ⊗ₜ[ℝ] (e X₀ : R.lieAlgebra))) x =
      (f (lam ∘ₗ j) (e X₀) - rho (f '' Δ₀) (e X₀)) • x
    rw [R.complexAdjoint_inv_cartanConj_tmul hi, R.rho_cartanConjForms hi,
      cartanConjForms_apply_cartanConjLieEquiv, cartanConjForms_apply_cartanConjLieEquiv]
    exact hweight X₀
  · intro X
    change ρ (R.complexAdjoint k⁻¹ ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))) x = _
    rw [complexAdjoint_tmul, R.adjoint_eq_self_of_mem_lieSplitComponent hR k⁻¹ X.property]
    exact hsplit X
  · intro z
    rw [show ρ' = ρ.comp (R.complexAdjoint k⁻¹).toLieHom from rfl, R.lift_comp_complexAdjoint,
      AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      innerTypeEnvelopingCenter A G R hR k⁻¹ z z.property]
    exact hcentre z

/-- Conjugation by the maximal compact subgroup carries the Harish-Chandra data of a
limit of discrete series to the conjugate compact Cartan. -/
theorem isLimitOfDiscreteSeries_cartanConj (hR : R.IsInnerType) (a : R.maximalCompact)
    (ha : R.conjSubalgebra (a : G) 𝔱 = 𝔱') (h𝔱' : R.IsCompactCartan 𝔱')
    {lam : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {δ : HilbertRepresentation.{v, w} G}
    (hδ : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ) :
    R.IsLimitOfDiscreteSeries 𝔱' (R.cartanConjForms ha lam) (R.cartanConjForms ha '' Δ) δ := by
  obtain ⟨h𝔱, hHC, hΔ, hdom, mu, hmu, hmudom, hreg, mS, bS, m, π, hπ, H, hH, hirr, χ, hχ,
    ρδ, dδ, ρπ, dπ, ρH, dH, hHCδ, hHCπ, hHCH, ⟨x, hx, hw, hr⟩, hT⟩ := hδ
  let := mS
  let := bS
  let e := R.cartanConjLieEquiv ha
  let f := R.cartanConjForms ha
  let a₀ : R.zeroGroup := ⟨a, R.maximalCompact_le_zeroGroup a.property⟩
  have ha₀ : R.conjSubalgebra (a₀ : G) 𝔱 = 𝔱' := ha
  have hreg' := R.isRegularParameter_cartanConjForms ha h𝔱'.2 hreg
  have hπ' := R.isDiscreteSeriesOfParameter_cartanConj hR ha₀ h𝔱' hπ
  rw [map_add] at hreg' hπ'
  refine ⟨h𝔱', R.isHarishChandraParameter_cartanConjForms ha h𝔱'.2 hHC,
    R.isPositiveSystem_cartanConjForms ha hΔ, R.isDominant_cartanConjForms ha h𝔱'.2 hdom,
    f mu, R.isAnalyticallyIntegral_cartanConjForms ha hmu,
    R.isDominant_cartanConjForms ha h𝔱'.2 hmudom, hreg',
    mS, bS, m, π, hπ', H, hH, hirr, χ,
    R.isInfinitesimalCharacterOfParameter_cartanConj ha hR h𝔱 h𝔱' hχ,
    ρδ, dδ, ρπ, dπ, ρH, dH, hHCδ, hHCπ, hHCH, ?_, hT⟩
  have hcov (Y : R.complexLieAlgebra) :
      ρH a (dH Y x) = dH (R.complexAdjoint (a : G) Y) (ρH a x) := by
    have he := hHCH.2.2.2.2.2 a Y x
    rwa [harishChandraPair_ad, VoganThetaParabolic.pairAdjoint_eq_complexAdjoint] at he
  refine ⟨ρH a x, ?_, ?_, ?_⟩
  · intro h0
    apply hx
    have he := congrArg (fun y => ρH a⁻¹ y) h0
    rwa [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      at he
  · intro X
    obtain ⟨Y, hY⟩ := e.surjective X
    rw [← hY]
    change dH ((1 : ℂ) ⊗ₜ[ℝ] (e Y : R.lieAlgebra)) (ρH a x) = (-f mu (e Y)) • ρH a x
    rw [cartanConjForms_apply_cartanConjLieEquiv, show (e Y : R.lieAlgebra) =
      R.adjoint a Y from R.coe_cartanConjLieEquiv ha Y, ← complexAdjoint_tmul, ← hcov, hw, map_smul]
  · intro β hβ Y hY
    obtain ⟨α, hα, rfl⟩ := hβ
    obtain ⟨Z, hZ⟩ := (R.complexAdjoint a).surjective Y
    rw [← hZ] at hY ⊢
    change R.complexAdjoint a Z ∈ R.rootSpace 𝔱' (-(f α)) at hY
    have hZ' := (R.complexAdjoint_mem_rootSpace_conj_iff ha (-α) Z).mp
      (by simpa only [map_neg] using hY)
    change dH (R.complexAdjoint a Z) (ρH a x) = 0
    rw [← hcov, hr α hα Z hZ', map_zero]

end Langlands.RealReductive.RealReductiveGroup
