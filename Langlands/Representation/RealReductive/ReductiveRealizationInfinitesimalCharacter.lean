import Langlands.Representation.RealReductive.ReductiveRealizationDiscreteSeriesParameter
import Langlands.Representation.RealReductive.TensoringFunctorTransport

/-! # Infinitesimal characters under equivalences of linear realizations -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.LieEnvelopingEquiv (enveloping center)

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup A G) (S : RealReductiveGroup A H)
  (e : G ≃ₜ* H) (he : ∀ g, S.toUnits (e g) = R.toUnits g)
  (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (hD : R.dagger = S.dagger)

local notation "l" => R.lieAlgEquivOfToUnitsEquiv e S he
local notation "j" => R.complexLieAlgEquivOfToUnitsEquiv S e he
local notation "𝔱'" => R.subalgebraOfToUnitsEquiv S e he 𝔱
local notation "b" => R.subalgebraEquivOfToUnitsEquiv S e he 𝔱
local notation "F" => R.cartanFormEquivOfToUnitsEquiv S e he 𝔱
local notation "𝔨𝔱" => (𝔱 ⊓ R.realKAlgebra : LieSubalgebra ℝ R.lieAlgebra)
local notation "𝔨𝔱'" => (𝔱' ⊓ S.realKAlgebra : LieSubalgebra ℝ S.lieAlgebra)

include hD in
private theorem compactPart_subalgebraOfToUnitsEquiv :
    R.subalgebraOfToUnitsEquiv S e he 𝔨𝔱 = 𝔨𝔱' := by
  ext Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨⟨X, hX.1, rfl⟩, (R.mem_realKAlgebra_lieAlgEquivOfToUnitsEquiv_iff S e he hD X).mpr hX.2⟩
  · rintro ⟨⟨X, hX, rfl⟩, hK⟩
    exact ⟨X, ⟨hX, (R.mem_realKAlgebra_lieAlgEquivOfToUnitsEquiv_iff S e he hD X).mp hK⟩, rfl⟩

/-- The equivalence on Cartan subalgebras restricts to their compact parts. -/
def compactPartEquivOfToUnitsEquiv : 𝔨𝔱 ≃ₗ⁅ℝ⁆ 𝔨𝔱' :=
  R.compactPart_subalgebraOfToUnitsEquiv S e he 𝔱 hD ▸
    R.subalgebraEquivOfToUnitsEquiv S e he 𝔨𝔱

local notation "bK" => R.compactPartEquivOfToUnitsEquiv S e he 𝔱 hD
local notation "FK" => LinearEquiv.congrLeft ℂ ℂ (LieEquiv.toLinearEquiv bK)

private theorem coe_compactPartEquivOfToUnitsEquiv (X : 𝔨𝔱) : (bK X).val = l X.val := by
  have h {Q : LieSubalgebra ℝ S.lieAlgebra}
      (hQ : R.subalgebraOfToUnitsEquiv S e he 𝔨𝔱 = Q) :
      ((hQ ▸ R.subalgebraEquivOfToUnitsEquiv S e he 𝔨𝔱 : 𝔨𝔱 ≃ₗ⁅ℝ⁆ Q) X).val = l X.val := by
    subst Q
    rfl
  exact h (R.compactPart_subalgebraOfToUnitsEquiv S e he 𝔱 hD)

include he hD in
private theorem compactPartInclusion_compactPartEquiv (X : 𝔨𝔱) :
    S.compactPartInclusion 𝔱' (bK X) = b (R.compactPartInclusion 𝔱 X) := by
  apply Subtype.ext
  exact R.coe_compactPartEquivOfToUnitsEquiv S e he 𝔱 hD X

private theorem compactPartFormEquiv_apply (α : 𝔨𝔱 →ₗ[ℝ] ℂ) (X : 𝔨𝔱) :
    FK α (bK X) = α X := by
  change α ((bK).symm (bK X)) = α X
  rw [LieEquiv.symm_apply_apply]

private theorem compactPartFormEquiv_comp (lam : 𝔱 →ₗ[ℝ] ℂ) :
    FK (lam ∘ₗ R.compactPartInclusion 𝔱) = F lam ∘ₗ S.compactPartInclusion 𝔱' := by
  ext Y
  obtain ⟨X, hX⟩ := (bK).surjective Y
  rw [← hX]
  change FK (lam ∘ₗ R.compactPartInclusion 𝔱) (bK X) = F lam (S.compactPartInclusion 𝔱' (bK X))
  rw [R.compactPartFormEquiv_apply S e he 𝔱 hD, R.compactPartInclusion_compactPartEquiv S e he 𝔱 hD,
    cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv, LinearMap.comp_apply]

private theorem mem_rootSpace_compactPartFormEquiv_iff (α : 𝔨𝔱 →ₗ[ℝ] ℂ) (Y : R.complexLieAlgebra) :
    j Y ∈ S.rootSpace 𝔨𝔱' (FK α) ↔ Y ∈ R.rootSpace 𝔨𝔱 α := by
  have h {Q : LieSubalgebra ℝ S.lieAlgebra}
      (hQ : R.subalgebraOfToUnitsEquiv S e he 𝔨𝔱 = Q) :
      let E : 𝔨𝔱 ≃ₗ⁅ℝ⁆ Q := hQ ▸ R.subalgebraEquivOfToUnitsEquiv S e he 𝔨𝔱
      j Y ∈ S.rootSpace Q (LinearEquiv.congrLeft ℂ ℂ E.toLinearEquiv α) ↔
        Y ∈ R.rootSpace 𝔨𝔱 α := by
    subst Q
    exact R.mem_rootSpace_complexLieAlgEquivOfToUnitsEquiv_iff S e he 𝔨𝔱 α Y
  exact h (R.compactPart_subalgebraOfToUnitsEquiv S e he 𝔱 hD)

include hD in
private theorem isPositiveSystem_compactPartFormEquiv {Δ : Set (𝔨𝔱 →ₗ[ℝ] ℂ)}
    (hΔ : R.IsPositiveSystem 𝔨𝔱 Δ) : S.IsPositiveSystem 𝔨𝔱' (FK '' Δ) := by
  have h {Q : LieSubalgebra ℝ S.lieAlgebra}
      (hQ : R.subalgebraOfToUnitsEquiv S e he 𝔨𝔱 = Q) :
      let E : 𝔨𝔱 ≃ₗ⁅ℝ⁆ Q := hQ ▸ R.subalgebraEquivOfToUnitsEquiv S e he 𝔨𝔱
      S.IsPositiveSystem Q (LinearEquiv.congrLeft ℂ ℂ E.toLinearEquiv '' Δ) := by
    subst Q
    exact R.isPositiveSystem_cartanFormEquivOfToUnitsEquiv S e he 𝔨𝔱 hΔ
  exact h (R.compactPart_subalgebraOfToUnitsEquiv S e he 𝔱 hD)

include hD in
/-- Transport the infinitesimal character of a parameter on a compact Cartan subalgebra
with zero split form. -/
theorem isInfinitesimalCharacterOfParameter_toUnitsEquiv
    (h𝔱 : R.IsCompactCartan 𝔱) {lam : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    {χ : R.envelopingCenter → ℂ}
    (hχ : R.IsInfinitesimalCharacterOfParameter 𝔱
      ((fun α => α ∘ₗ R.compactPartInclusion 𝔱) '' Δ) (lam ∘ₗ R.compactPartInclusion 𝔱) 0 χ) :
    S.IsInfinitesimalCharacterOfParameter 𝔱'
      ((fun α => α ∘ₗ S.compactPartInclusion 𝔱') '' (F '' Δ))
      (F lam ∘ₗ S.compactPartInclusion 𝔱') 0 (transportCentralCharacter j χ) := by
  let ΔK := (fun α => α ∘ₗ R.compactPartInclusion 𝔱) '' Δ
  let ΔK' := (fun α => α ∘ₗ S.compactPartInclusion 𝔱') '' (F '' Δ)
  have hΔ : FK '' ΔK = ΔK' := by
    change FK '' ((fun α => α ∘ₗ R.compactPartInclusion 𝔱) '' Δ) =
      (fun α => α ∘ₗ S.compactPartInclusion 𝔱') '' (F '' Δ)
    rw [Set.image_image, Set.image_image]
    exact congrArg (fun f => f '' Δ) (funext (R.compactPartFormEquiv_comp S e he 𝔱 hD))
  have hρ : rho (FK '' ΔK) = FK (rho ΔK) :=
    rho_image_comp_of_surjective (bK).symm.toLinearEquiv.toLinearMap (bK).symm.surjective ΔK
  have h𝔱' := R.isCompactCartan_subalgebraOfToUnitsEquiv S e he 𝔱 hD h𝔱
  obtain ⟨_, hPos, W, hWAdd, hWMod, d, x, hx, hr, hw, _, hc⟩ := hχ
  let d' : S.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W := d.comp (j).symm.toLieHom
  have hd (Y : R.complexLieAlgebra) (y : W) : d Y y = d' (j Y) y := by
    change d Y y = d ((j).symm (j Y)) y
    rw [LieEquiv.symm_apply_apply]
  change S.IsInfinitesimalCharacterOfParameter 𝔱' ΔK' _ 0 _
  rw [← hΔ, ← R.compactPartFormEquiv_comp S e he 𝔱 hD]
  refine ⟨h𝔱'.isEllipticCartan,
    R.isPositiveSystem_compactPartFormEquiv S e he 𝔱 hD hPos,
    W, hWAdd, hWMod, d', x, hx, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨α, hα, rfl⟩ Y hY
    obtain ⟨Z, rfl⟩ := (j).surjective Y
    change j Z ∈ S.rootSpace 𝔨𝔱' (FK α) at hY
    exact (hd Z x).symm.trans (hr α hα Z
      ((R.mem_rootSpace_compactPartFormEquiv_iff S e he 𝔱 hD α Z).mp hY))
  · intro Y
    obtain ⟨X, hX⟩ := (bK).surjective Y
    rw [← hX]
    change d' ((1 : ℂ) ⊗ₜ[ℝ] (bK X).val) x =
      (FK (lam ∘ₗ R.compactPartInclusion 𝔱) (bK X) - rho (FK '' ΔK) (bK X)) • x
    rw [R.coe_compactPartEquivOfToUnitsEquiv S e he 𝔱 hD,
      ← complexLieAlgEquivOfToUnitsEquiv_tmul, ← hd, hρ,
      R.compactPartFormEquiv_apply S e he 𝔱 hD, R.compactPartFormEquiv_apply S e he 𝔱 hD]
    exact hw X
  · intro X
    have hX : X = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp
      (S.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱' ▸ X.property))
    rw [hX]
    simp
  · intro z'
    obtain ⟨z, rfl⟩ := (center (enveloping j)).surjective z'
    have h := lift_enveloping_apply_of_intertwines j (LinearEquiv.refl ℂ W) hd z x
    exact h.symm.trans ((hc z).trans
      (congrArg (fun c : ℂ => c • x) (transportCentralCharacter_apply_center j χ z).symm))

end Langlands.RealReductive.RealReductiveGroup
