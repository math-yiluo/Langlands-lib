import Langlands.Representation.RealReductive.ReductiveRealizationDiscreteSeriesFormula
import Langlands.Representation.RealReductive.CompactCartanCharacterDataProof
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorReductionStatement
import Langlands.Representation.RealReductive.ReductiveRealizationCartanParameters

/-! # Compact Cartan character formulas under equivalences of linear realizations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup A G) (S : RealReductiveGroup A H)
  (e : G ≃ₜ* H) (he : ∀ g, S.toUnits (e g) = R.toUnits g)
  (𝔱 : LieSubalgebra ℝ R.lieAlgebra)

local notation "𝔱'" => R.subalgebraOfToUnitsEquiv S e he 𝔱
local notation "L" => R.lieAlgEquivOfToUnitsEquiv e S he
local notation "b" => R.subalgebraEquivOfToUnitsEquiv S e he 𝔱
local notation "F" => R.cartanFormEquivOfToUnitsEquiv S e he 𝔱
local notation "E" => R.compactCartanEquivOfToUnitsEquiv S e he 𝔱
local notation "J" => R.complexLieAlgEquivOfToUnitsEquiv S e he
local notation "B" => R.compactCartanSubgroup 𝔱
local notation "B'" => S.compactCartanSubgroup 𝔱'
local notation "G₀" => Subgroup.connectedComponentOfOne G
local notation "H₀" => Subgroup.connectedComponentOfOne H
local notation "N" => weylNormalizer G₀ B
local notation "N'" => weylNormalizer H₀ B'

local notation "eN" => R.compactWeylNormalizerEquivOfToUnitsEquiv S e he 𝔱

local notation "eW" => R.compactWeylEquivOfToUnitsEquiv S e he 𝔱

include e he in
private theorem finrank_pSpace_toUnitsEquiv (hd : R.dagger = S.dagger) :
    Module.finrank ℝ R.pSpace = Module.finrank ℝ S.pSpace := by
  have hp : R.pSpace.map (L).toLinearEquiv.toLinearMap = S.pSpace := by
    ext Y
    obtain ⟨X, rfl⟩ := (L).surjective Y
    have hpX : L X ∈ S.pSpace ↔ X ∈ R.pSpace := by
      rw [R.mem_pSpace, S.mem_pSpace, hd]
      rfl
    constructor
    · rintro ⟨Z, hZ, hZX⟩
      exact hpX.mpr ((L).injective hZX ▸ hZ)
    · intro hX
      exact ⟨X, hpX.mp hX, rfl⟩
  exact ((R.pSpace.equivMapOfInjective (L).toLinearEquiv.toLinearMap (L).injective).trans
    (LinearEquiv.ofEq _ _ hp)).finrank_eq

set_option maxHeartbeats 1300000 in
/-- The compact Cartan formula is preserved by a group equivalence that identifies the
realizations and their Cartan involutions. -/
theorem isCompactCartanCharacterFormula_toUnitsEquiv (hd : R.dagger = S.dagger)
    (h₀ : R.zeroGroup = ⊤) (h𝔱 : R.IsCompactCartan 𝔱) {lam : 𝔱 →ₗ[ℝ] ℂ}
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {Θ : H → ℂ}
    (hformula : R.IsCompactCartanCharacterFormula 𝔱 lam Δ (Θ ∘ e ∘ Subtype.val)) :
    S.IsCompactCartanCharacterFormula 𝔱' (F lam) (F '' Δ) (Θ ∘ Subtype.val) := by
  obtain ⟨ξ, d, ζ, hcont, hξ, hζ, hΘ⟩ := hformula
  refine ⟨fun w => (ξ ((eW).symm w)).comp (E).symm.toMonoidHom, fun w => d ((eW).symm w),
    fun α => (ζ ((F).symm α)).comp (E).symm.toMonoidHom,
    fun w => (hcont ((eW).symm w)).comp (E).symm.continuous, ?_, ?_, ?_⟩
  · intro m hm hm'
    obtain ⟨n, rfl⟩ := (eN).surjective m
    have hmk : (eW).symm (QuotientGroup.mk (eN n)) = QuotientGroup.mk n := by
      rw [← compactWeylEquivOfToUnitsEquiv_mk, (eW).symm_apply_apply]
    simp only [hmk]
    have hn := (compactCartanCharacterData R 𝔱 h𝔱).2.1 (n : G) n.property
    have hn' := (compactCartanCharacterData R 𝔱 h𝔱).2.1 (n⁻¹ : N) (n⁻¹).property
    obtain ⟨hdiff, hdet⟩ := hξ n hn hn'
    refine ⟨?_, ?_⟩
    · have hact : F (R.weylAct 𝔱 n hn' lam) = S.weylAct 𝔱' (eN n) hm' (F lam) := by
        apply LinearMap.ext
        intro Y
        obtain ⟨X, rfl⟩ := (b).surjective Y
        change F (R.weylAct 𝔱 n hn' lam) (b X) = S.weylAct 𝔱' (eN n) hm' (F lam) (b X)
        rw [cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv, weylAct_apply, weylAct_apply]
        have hX : (⟨S.adjoint (eN n : H)⁻¹ (b X).val, hm' _ (b X).property⟩ : 𝔱') =
            b ⟨R.adjoint (n : G)⁻¹ (X : R.lieAlgebra), hn' _ X.property⟩ := by
          apply Subtype.ext
          change S.adjoint (e (n : G))⁻¹ (L X.val) = L (R.adjoint (n : G)⁻¹ X.val)
          rw [← map_inv e, R.lieAlgEquivOfToUnitsEquiv_adjoint e S he]
        rw [hX, cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv]
      have h := R.isCharacterDifferential_cartanFormEquivOfToUnitsEquiv S e he 𝔱 hdiff
      rwa [map_sub, hact, ← R.rho_cartanFormEquivOfToUnitsEquiv S e he 𝔱 Δ] at h
    · let f : 𝔱.toSubmodule ≃ₗ[ℝ] (𝔱').toSubmodule := (b).toLinearEquiv
      have hconj : (S.adjoint (eN n : H)).toLinearMap.restrict hm =
          (f : 𝔱.toSubmodule →ₗ[ℝ] (𝔱').toSubmodule) ∘ₗ
            (R.adjoint (n : G)).toLinearMap.restrict hn ∘ₗ
            (f.symm : (𝔱').toSubmodule →ₗ[ℝ] 𝔱.toSubmodule) := by
        apply LinearMap.ext
        intro Y
        obtain ⟨X, rfl⟩ := f.surjective Y
        apply Subtype.ext
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, f.symm_apply_apply]
        exact (R.lieAlgEquivOfToUnitsEquiv_adjoint e S he (n : G) X.val).symm
      rw [hconj, LinearMap.det_conj]
      exact hdet
  · rintro _ ⟨α, hα, rfl⟩ c Y hY
    obtain ⟨X, rfl⟩ := (J).surjective Y
    rw [← map_neg] at hY
    have hX := (R.mem_rootSpace_complexLieAlgEquivOfToUnitsEquiv_iff S e he 𝔱 (-α) X).mp hY
    have h := congrArg J (hζ α hα ((E).symm c) X hX)
    rw [R.complexLieAlgEquivOfToUnitsEquiv_adjoint S e he, map_smul] at h
    have hc : e ((E).symm c : G) = (c : H) := congrArg Subtype.val ((E).apply_symm_apply c)
    change S.complexAdjoint (c : H) (J X) =
      ((ζ ((F).symm (F α)) ((E).symm c) : ℂˣ) : ℂ) • J X
    simpa only [hc, LinearEquiv.symm_apply_apply] using h
  · intro g hg hreg
    let g₀ : R.zeroGroup := ⟨e.symm (g : H), h₀.symm ▸ Subgroup.mem_top _⟩
    have hg₀ : (g₀ : G) ∈ B :=
      (R.mem_compactCartanSubgroup_toUnitsEquiv_iff S e he 𝔱 g₀).mp (by
        change e (e.symm (g : H)) ∈ B'
        rwa [e.apply_symm_apply])
    have he₀ : e (g₀ : G) = (g : H) := e.apply_symm_apply g
    have hreg₀ : R.IsRegular (g₀ : G) := by
      unfold IsRegular at hreg ⊢
      rwa [← R.weylDiscriminant_toUnitsEquiv S e he (g₀ : G), he₀]
    have hc : (E).symm.toMonoidHom ⟨g, hg⟩ = ⟨g₀, hg₀⟩ := rfl
    have h𝔱' := R.isCompactCartan_subalgebraOfToUnitsEquiv S e he 𝔱 hd h𝔱
    have hn : Module.finrank ℝ S.lieSplitComponent = Module.finrank ℝ R.lieSplitComponent := by
      rw [S.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱', R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱,
        finrank_bot, finrank_bot]
    simp only [MonoidHom.comp_apply, hc]
    rw [finprod_mem_image (F).injective.injOn, ← finrank_pSpace_toUnitsEquiv R S e he hd, hn]
    simp only [LinearEquiv.symm_apply_apply]
    have hsum : (∑ᶠ w, d ((eW).symm w) * ((ξ ((eW).symm w) ⟨g₀, hg₀⟩ : ℂˣ) : ℂ)) =
        ∑ᶠ w, d w * ((ξ w ⟨g₀, hg₀⟩ : ℂˣ) : ℂ) :=
      finsum_comp_equiv (eW).symm.toEquiv (f := fun w => d w * ((ξ w ⟨g₀, hg₀⟩ : ℂˣ) : ℂ))
    rw [hsum]
    simpa only [Function.comp_apply, he₀] using hΘ g₀ hg₀ hreg₀

end Langlands.RealReductive.RealReductiveGroup
