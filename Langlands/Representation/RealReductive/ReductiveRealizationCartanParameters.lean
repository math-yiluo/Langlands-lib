import Langlands.Representation.RealReductive.Bridge.BasicDataInfinitesimalCharacterExistence
import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra
import Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeTransport
import Langlands.Representation.RealReductive.LimitOfDiscreteSeries
import Langlands.Representation.RealReductive.ReductiveRealizationHarishChandraActions

/-! # Cartan parameters under equivalences of linear realizations -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup 𝔸 G) (S : RealReductiveGroup 𝔸 H)
  (e : G ≃ₜ* H) (he : ∀ g, S.toUnits (e g) = R.toUnits g)

local notation "l" => R.lieAlgEquivOfToUnitsEquiv e S he
local notation "j" => R.complexLieAlgEquivOfToUnitsEquiv S e he

variable (𝔱 : LieSubalgebra ℝ R.lieAlgebra)

/-- Carry a Lie subalgebra across the identification of the real Lie algebras. -/
def subalgebraOfToUnitsEquiv : LieSubalgebra ℝ S.lieAlgebra :=
  𝔱.map (l).toLieHom

local notation "𝔱'" => R.subalgebraOfToUnitsEquiv S e he 𝔱

/-- The identification of the Lie algebras restricted to a subalgebra and its image. -/
def subalgebraEquivOfToUnitsEquiv : 𝔱 ≃ₗ⁅ℝ⁆ 𝔱' :=
  𝔱.equivMapOfInjective (l).toLieHom (l).injective

local notation "b" => R.subalgebraEquivOfToUnitsEquiv S e he 𝔱

@[simp] theorem coe_subalgebraEquivOfToUnitsEquiv (X : 𝔱) :
    (b X).val = l X.val :=
  rfl

theorem isCartanSubalgebra_subalgebraOfToUnitsEquiv (h𝔱 : R.IsCartanSubalgebra 𝔱) :
    S.IsCartanSubalgebra 𝔱' := by
  let : 𝔱.IsCartanSubalgebra := h𝔱
  exact LieSubalgebra.isCartanSubalgebra_map l 𝔱

theorem mem_realKAlgebra_lieAlgEquivOfToUnitsEquiv_iff (hD : R.dagger = S.dagger)
    (X : R.lieAlgebra) : l X ∈ S.realKAlgebra ↔ X ∈ R.realKAlgebra := by
  rw [mem_realKAlgebra, mem_realKAlgebra, ← hD]
  rfl

theorem isCompactCartan_subalgebraOfToUnitsEquiv (hD : R.dagger = S.dagger)
    (h𝔱 : R.IsCompactCartan 𝔱) : S.IsCompactCartan 𝔱' := by
  refine ⟨R.isCartanSubalgebra_subalgebraOfToUnitsEquiv S e he 𝔱 h𝔱.1, ?_⟩
  rintro _ ⟨X, hX, rfl⟩
  exact (R.mem_realKAlgebra_lieAlgEquivOfToUnitsEquiv_iff S e he hD X).mpr (h𝔱.2 hX)

/-- Carry a form across the identification of the Cartan subalgebras. -/
def cartanFormEquivOfToUnitsEquiv : (𝔱 →ₗ[ℝ] ℂ) ≃ₗ[ℂ] (𝔱' →ₗ[ℝ] ℂ) :=
  LinearEquiv.congrLeft ℂ ℂ (b).toLinearEquiv

local notation "F" => R.cartanFormEquivOfToUnitsEquiv S e he 𝔱

theorem cartanFormEquivOfToUnitsEquiv_apply (α : 𝔱 →ₗ[ℝ] ℂ) (X : 𝔱') :
    F α X = α ((b).symm X) :=
  rfl

@[simp] theorem cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv
    (α : 𝔱 →ₗ[ℝ] ℂ) (X : 𝔱) : F α (b X) = α X := by
  rw [cartanFormEquivOfToUnitsEquiv_apply, LieEquiv.symm_apply_apply]

theorem mem_compactCartanSubgroup_toUnitsEquiv_iff (g : G) :
    e g ∈ S.compactCartanSubgroup 𝔱' ↔ g ∈ R.compactCartanSubgroup 𝔱 := by
  rw [mem_compactCartanSubgroup, mem_compactCartanSubgroup]
  refine and_congr ?_ ?_
  · refine ⟨fun hg => ?_, fun hg => ?_⟩
    · let E := identityComponentEquivOfContinuousMulEquiv e
      let x : Subgroup.connectedComponentOfOne H := ⟨e g, hg⟩
      let h := E.symm x
      have hh : (h : G) = g := e.injective (congrArg Subtype.val (E.apply_symm_apply x))
      exact hh ▸ h.property
    · exact (identityComponentEquivOfContinuousMulEquiv e ⟨g, hg⟩).property
  · constructor
    · intro hg X hX
      apply (l).injective
      change l (R.adjoint g X) = l X
      rw [R.lieAlgEquivOfToUnitsEquiv_adjoint e S he]
      exact hg (l X) ⟨X, hX, rfl⟩
    · rintro hg _ ⟨X, hX, rfl⟩
      exact (R.lieAlgEquivOfToUnitsEquiv_adjoint e S he g X).symm.trans (congrArg l (hg X hX))

/-- The topological group equivalence identifies the compact Cartan subgroups. -/
def compactCartanEquivOfToUnitsEquiv : R.compactCartanSubgroup 𝔱 ≃ₜ* S.compactCartanSubgroup 𝔱' where
  toFun g := ⟨e g, (R.mem_compactCartanSubgroup_toUnitsEquiv_iff S e he 𝔱 g).mpr g.property⟩
  invFun h := ⟨e.symm h, (R.mem_compactCartanSubgroup_toUnitsEquiv_iff S e he 𝔱 (e.symm h)).mp
    (by simpa only [e.apply_symm_apply] using h.property)⟩
  left_inv g := Subtype.ext (e.symm_apply_apply g)
  right_inv h := Subtype.ext (e.apply_symm_apply h)
  map_mul' g h := Subtype.ext (map_mul e g.val h.val)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

local notation "B" => R.compactCartanEquivOfToUnitsEquiv S e he 𝔱

@[simp] theorem coe_compactCartanEquivOfToUnitsEquiv (g : R.compactCartanSubgroup 𝔱) :
    (B g).val = e g :=
  rfl

theorem mem_rootSpace_complexLieAlgEquivOfToUnitsEquiv_iff
    (α : 𝔱 →ₗ[ℝ] ℂ) (Y : R.complexLieAlgebra) :
    j Y ∈ S.rootSpace 𝔱' (F α) ↔ Y ∈ R.rootSpace 𝔱 α := by
  rw [mem_rootSpace, mem_rootSpace]
  have hbr (X : 𝔱) : ⁅(1 : ℂ) ⊗ₜ[ℝ] (b X).val, j Y⁆ = j ⁅(1 : ℂ) ⊗ₜ[ℝ] X.val, Y⁆ := by
    rw [LieEquiv.map_lie, complexLieAlgEquivOfToUnitsEquiv_tmul, coe_subalgebraEquivOfToUnitsEquiv]
  constructor
  · intro h X
    apply (j).injective
    change j ⁅(1 : ℂ) ⊗ₜ[ℝ] X.val, Y⁆ = j (α X • Y)
    rw [map_smul, ← hbr, h (b X), cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv]
  · intro h X
    obtain ⟨Z, rfl⟩ := (b).surjective X
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] (b Z).val, j Y⁆ = F α (b Z) • j Y
    rw [hbr, h Z, map_smul, cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv]

theorem map_rootSpace_complexLieAlgEquivOfToUnitsEquiv (α : 𝔱 →ₗ[ℝ] ℂ) :
    (R.rootSpace 𝔱 α).map (j).toLinearEquiv.toLinearMap = S.rootSpace 𝔱' (F α) := by
  ext Y
  obtain ⟨Z, rfl⟩ := (j).surjective Y
  rw [Submodule.mem_map_equiv]
  change (j).symm (j Z) ∈ R.rootSpace 𝔱 α ↔ j Z ∈ S.rootSpace 𝔱' (F α)
  rw [LieEquiv.symm_apply_apply, R.mem_rootSpace_complexLieAlgEquivOfToUnitsEquiv_iff S e he 𝔱]

theorem isRoot_cartanFormEquivOfToUnitsEquiv_iff (α : 𝔱 →ₗ[ℝ] ℂ) :
    S.IsRoot 𝔱' (F α) ↔ R.IsRoot 𝔱 α := by
  unfold IsRoot
  rw [← (F).map_zero, ← R.map_rootSpace_complexLieAlgEquivOfToUnitsEquiv S e he 𝔱,
    ← Submodule.map_bot (j).toLinearEquiv.toLinearMap]
  exact and_congr (not_congr (F).injective.eq_iff)
    (not_congr (Submodule.map_injective_of_injective (j).injective).eq_iff)

theorem map_kAlgebra_complexLieAlgEquivOfToUnitsEquiv (hD : R.dagger = S.dagger) :
    R.kAlgebra.toSubmodule.map (j).toLinearEquiv.toLinearMap = S.kAlgebra.toSubmodule := by
  rw [R.kAlgebra_toSubmodule_eq_span, S.kAlgebra_toSubmodule_eq_span,
    Submodule.map_span, Set.image_image]
  congr 1
  ext Y
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨l X, (R.mem_realKAlgebra_lieAlgEquivOfToUnitsEquiv_iff S e he hD X).mpr hX, rfl⟩
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨Z, rfl⟩ := (l).surjective X
    exact ⟨Z, (R.mem_realKAlgebra_lieAlgEquivOfToUnitsEquiv_iff S e he hD Z).mp hX, rfl⟩

theorem isCompactRoot_cartanFormEquivOfToUnitsEquiv_iff (hD : R.dagger = S.dagger)
    (α : 𝔱 →ₗ[ℝ] ℂ) : S.IsCompactRoot 𝔱' (F α) ↔ R.IsCompactRoot 𝔱 α := by
  unfold IsCompactRoot
  rw [R.isRoot_cartanFormEquivOfToUnitsEquiv_iff S e he 𝔱,
    ← R.map_rootSpace_complexLieAlgEquivOfToUnitsEquiv S e he 𝔱,
    ← R.map_kAlgebra_complexLieAlgEquivOfToUnitsEquiv S e he hD,
    Submodule.map_le_map_iff_of_injective (j).toLinearEquiv.injective]

theorem rootPairing_cartanFormEquivOfToUnitsEquiv (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (lam α : 𝔱 →ₗ[ℝ] ℂ) : S.rootPairing 𝔱' (F lam) (F α) = R.rootPairing 𝔱 lam α := by
  have hvec : S.IsCorootVector 𝔱' (F α) (b (R.corootVector 𝔱 α)) := by
    intro X
    obtain ⟨Z, rfl⟩ := (b).surjective X
    have hZ := R.isCorootVector_corootVector 𝔱 (R.existsUnique_isCorootVector h𝔱 α).exists Z
    change -traceForm ((b (R.corootVector 𝔱 α)).val : 𝔸) ((b Z).val : 𝔸) = (F α (b Z)).im
    rw [cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv]
    exact hZ
  obtain ⟨_, _, huniq⟩ := S.existsUnique_isCorootVector
    (R.isCartanSubalgebra_subalgebraOfToUnitsEquiv S e he 𝔱 h𝔱) (F α)
  have hc : S.corootVector 𝔱' (F α) = b (R.corootVector 𝔱 α) :=
    (huniq _ (S.isCorootVector_corootVector 𝔱' ⟨_, hvec⟩)).trans (huniq _ hvec).symm
  rw [rootPairing, hc, cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv, rootPairing]

theorem rho_cartanFormEquivOfToUnitsEquiv (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) :
    rho (F '' Δ) = F (rho Δ) :=
  rho_image_comp_of_surjective (b).symm.toLinearEquiv.toLinearMap (b).symm.surjective Δ

theorem isPositiveSystem_cartanFormEquivOfToUnitsEquiv {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    (hΔ : R.IsPositiveSystem 𝔱 Δ) : S.IsPositiveSystem 𝔱' (F '' Δ) := by
  obtain ⟨X, hX, rfl⟩ := hΔ
  refine ⟨b X, ?_, ?_⟩
  · intro β hβ
    obtain ⟨α, rfl⟩ := (F).surjective β
    rw [cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv]
    exact hX α ((R.isRoot_cartanFormEquivOfToUnitsEquiv_iff S e he 𝔱 α).mp hβ)
  · ext β
    obtain ⟨α, rfl⟩ := (F).surjective β
    rw [Set.mem_image_iff_of_inverse (F).symm_apply_apply (F).apply_symm_apply]
    simp only [LinearEquiv.symm_apply_apply, positiveRootsOf, Set.mem_ofPred_eq,
      isRoot_cartanFormEquivOfToUnitsEquiv_iff, cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv]

theorem isDominant_cartanFormEquivOfToUnitsEquiv (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {lam : 𝔱 →ₗ[ℝ] ℂ} (hDom : R.IsDominant 𝔱 Δ lam) :
    S.IsDominant 𝔱' (F '' Δ) (F lam) := by
  rintro _ ⟨α, hα, rfl⟩
  rw [rootPairing_cartanFormEquivOfToUnitsEquiv _ _ _ _ _ h𝔱]
  exact hDom α hα

theorem isRegularParameter_cartanFormEquivOfToUnitsEquiv (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hReg : R.IsRegularParameter 𝔱 lam) :
    S.IsRegularParameter 𝔱' (F lam) := by
  intro β hβ
  obtain ⟨α, rfl⟩ := (F).surjective β
  rw [rootPairing_cartanFormEquivOfToUnitsEquiv _ _ _ _ _ h𝔱]
  exact hReg α ((R.isRoot_cartanFormEquivOfToUnitsEquiv_iff S e he 𝔱 α).mp hβ)

theorem positiveRootsOfForm_cartanFormEquivOfToUnitsEquiv (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (lam : 𝔱 →ₗ[ℝ] ℂ) : S.positiveRootsOfForm 𝔱' (F lam) = F '' R.positiveRootsOfForm 𝔱 lam := by
  ext β
  obtain ⟨α, rfl⟩ := (F).surjective β
  rw [Set.mem_image_iff_of_inverse (F).symm_apply_apply (F).apply_symm_apply]
  simp only [LinearEquiv.symm_apply_apply, positiveRootsOfForm, Set.mem_ofPred_eq,
    isRoot_cartanFormEquivOfToUnitsEquiv_iff, rootPairing_cartanFormEquivOfToUnitsEquiv _ _ _ _ _ h𝔱]

theorem isCharacterDifferential_cartanFormEquivOfToUnitsEquiv
    {ξ : R.compactCartanSubgroup 𝔱 →* ℂˣ} {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hξ : R.IsCharacterDifferential 𝔱 ξ ν) :
    S.IsCharacterDifferential 𝔱' (ξ.comp (B).symm.toMonoidHom) (F ν) := by
  intro X g hg
  obtain ⟨Z, rfl⟩ := (b).surjective X
  obtain ⟨k, rfl⟩ := (B).surjective g
  have hk : k.val = R.exp Z.val := e.injective (by
    change e k.val = S.exp (b Z).val at hg
    simpa only [coe_subalgebraEquivOfToUnitsEquiv,
      exp_lieAlgEquivOfToUnitsEquiv] using hg)
  change ((ξ ((B).symm (B k)) : ℂˣ) : ℂ) = Complex.exp (F ν (b Z))
  simpa only [(B).symm_apply_apply,
    cartanFormEquivOfToUnitsEquiv_apply_subalgebraEquiv] using hξ Z k hk

theorem isAnalyticallyIntegral_cartanFormEquivOfToUnitsEquiv {ν : 𝔱 →ₗ[ℝ] ℂ}
    (hν : R.IsAnalyticallyIntegral 𝔱 ν) : S.IsAnalyticallyIntegral 𝔱' (F ν) := by
  obtain ⟨ξ, hc, hξ⟩ := hν
  exact ⟨ξ.comp (B).symm.toMonoidHom, hc.comp (B).symm.continuous,
    R.isCharacterDifferential_cartanFormEquivOfToUnitsEquiv S e he 𝔱 hξ⟩

theorem isHarishChandraParameter_cartanFormEquivOfToUnitsEquiv (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hlam : R.IsHarishChandraParameter 𝔱 lam) :
    S.IsHarishChandraParameter 𝔱' (F lam) := by
  obtain ⟨Δ, hΔ, hDom, hInt⟩ := hlam
  refine ⟨F '' Δ, R.isPositiveSystem_cartanFormEquivOfToUnitsEquiv S e he 𝔱 hΔ,
    R.isDominant_cartanFormEquivOfToUnitsEquiv S e he 𝔱 h𝔱 hDom, ?_⟩
  rw [rho_cartanFormEquivOfToUnitsEquiv, ← map_sub]
  exact R.isAnalyticallyIntegral_cartanFormEquivOfToUnitsEquiv S e he 𝔱 hInt

theorem isNondegenerateParameter_cartanFormEquivOfToUnitsEquiv (hD : R.dagger = S.dagger)
    (h𝔱 : R.IsCartanSubalgebra 𝔱) {lam : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    (hlam : R.IsNondegenerateParameter 𝔱 lam Δ) : S.IsNondegenerateParameter 𝔱' (F lam) (F '' Δ) := by
  intro β hβ hC
  obtain ⟨α, rfl⟩ := (F).surjective β
  rw [rootPairing_cartanFormEquivOfToUnitsEquiv _ _ _ _ _ h𝔱]
  apply hlam α _ ((R.isCompactRoot_cartanFormEquivOfToUnitsEquiv_iff S e he 𝔱 hD α).mp hC)
  refine ⟨?_, fun β hβ' γ hγ hEq => ?_⟩
  · obtain ⟨γ, hγ, heq⟩ := hβ.1
    exact (F).injective heq ▸ hγ
  · exact hβ.2 (F β) ⟨β, hβ', rfl⟩ (F γ) ⟨γ, hγ, rfl⟩
      ((congrArg F hEq).trans (map_add F β γ))

end Langlands.RealReductive.RealReductiveGroup
