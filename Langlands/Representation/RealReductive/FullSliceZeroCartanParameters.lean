import Langlands.Representation.RealReductive.CartanZeroRoots
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeTransport
import Langlands.Representation.RealReductive.EllipticCartanStructure
import Langlands.Representation.RealReductive.FullSliceRegularCharacter

/-! # Compact Cartan parameters on a full norm-one slice -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) (hI : R.IsInnerType)
  (h₀ : R.zeroGroup = ⊤) (t : LieSubalgebra ℝ R.lieAlgebra)

local notation "S" => R.zeroReductive hI
local notation "t₀" => R.zeroCartanSubalgebra hI t
local notation "res" => R.zeroCartanRootRestriction hI t

/-- Inclusion of the norm-one Lie algebra is an equivalence when the slice is full. -/
def zeroLieFullSliceEquiv : (S).lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra :=
  LieEquiv.ofBijective (R.zeroLieInclusion hI) ⟨R.zeroLieInclusion_injective hI, fun Y =>
    R.exists_zeroLieInclusion_eq hI (fun s => by
      rw [h₀]
      exact Subgroup.mem_top _)⟩

/-- The contracted Cartan is identified with the original Cartan on a full slice. -/
def zeroCartanFullSliceEquiv : t₀ ≃ₗ⁅ℝ⁆ t :=
  LieEquiv.ofBijective (R.zeroCartanInclusion hI t) ⟨
    fun _ _ he => Subtype.ext (R.zeroLieInclusion_injective hI (congrArg Subtype.val he)),
    fun X => by
      obtain ⟨Y, hY⟩ := (R.zeroLieFullSliceEquiv hI h₀).surjective X.val
      change R.zeroLieInclusion hI Y = X.val at hY
      have hY₀ : Y ∈ t₀ := by
        change R.zeroLieInclusion hI Y ∈ t
        rw [hY]
        exact X.property
      exact ⟨⟨Y, hY₀⟩, Subtype.ext hY⟩⟩

theorem zeroCartanFullSliceEquiv_apply (X : t₀) :
    R.zeroCartanFullSliceEquiv hI h₀ t X = R.zeroCartanInclusion hI t X :=
  rfl

include h₀ in
theorem rho_image_zeroCartanFullSlice (Δ : Set (t →ₗ[ℝ] ℂ)) :
    rho (res '' Δ) = res (rho Δ) := by
  let e := R.zeroCartanFullSliceEquiv hI h₀ t
  exact rho_image_comp_of_surjective e.toLieHom.toLinearMap e.surjective Δ

include h₀ in
theorem mem_compactCartanSubgroup_zeroReductive_iff [ConnectedSpace G]
    (ht : R.IsCartanSubalgebra t) (g : R.zeroGroup) :
    g ∈ (S).compactCartanSubgroup t₀ ↔ (g : G) ∈ R.compactCartanSubgroup t := by
  let : ConnectedSpace R.zeroGroup :=
    (R.fullSliceEquiv h₀).toHomeomorph.connectedSpace_iff.mpr inferInstance
  rw [R.compactCartanSubgroup_zeroCartanSubalgebra hI ht,
    connectedComponentOfOne_eq_top (Γ := R.zeroGroup), inf_top_eq,
    R.mem_cartanSubgroup, R.mem_compactCartanSubgroup, connectedComponentOfOne_eq_top (Γ := G)]
  simp

/-- Inclusion identifies the compact Cartan subgroups in the full-slice case. -/
def zeroCartanFullSliceGroupEquiv [ConnectedSpace G] (ht : R.IsCartanSubalgebra t) :
    (S).compactCartanSubgroup t₀ ≃ₜ* R.compactCartanSubgroup t where
  toFun b := ⟨(b.val : G),
    (R.mem_compactCartanSubgroup_zeroReductive_iff hI h₀ t ht b.val).mp b.property⟩
  invFun b := ⟨(R.fullSliceEquiv h₀).symm b.val,
    (R.mem_compactCartanSubgroup_zeroReductive_iff hI h₀ t ht _).mpr
      (by simpa only [R.coe_fullSliceEquiv_symm] using b.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((R.fullSliceEquiv h₀).symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem isCharacterDifferential_zeroCartanFullSlice [ConnectedSpace G]
    (ht : R.IsCartanSubalgebra t) {lam : t →ₗ[ℝ] ℂ}
    {ξ : R.compactCartanSubgroup t →* ℂˣ} (hξ : R.IsCharacterDifferential t ξ lam) :
    (S).IsCharacterDifferential t₀
      (ξ.comp (R.zeroCartanFullSliceGroupEquiv hI h₀ t ht).toMonoidHom) (res lam) := by
  intro X b hb
  apply hξ (R.zeroCartanInclusion hI t X)
  change ((b : R.zeroGroup) : G) = R.exp (R.zeroLieInclusion hI X)
  rw [hb, R.coe_exp_zeroReductive]

include h₀ in
theorem isRoot_zeroCartanFullSlice_iff (ht : R.IsCartanSubalgebra t) (α : t →ₗ[ℝ] ℂ) :
    (S).IsRoot t₀ (res α) ↔ R.IsRoot t α := by
  constructor
  · intro h
    have hExt := (R.isCartanRoot_comp_zeroCartanProjection_iff hI ht (res α)).mpr h
    have hform : (res α).comp (R.zeroCartanProjection hI ht) = α := by
      ext X
      obtain ⟨Y, rfl⟩ := (R.zeroCartanFullSliceEquiv hI h₀ t).surjective X
      change res α (R.zeroCartanProjection hI ht (R.zeroCartanInclusion hI t Y)) =
        α (R.zeroCartanInclusion hI t Y)
      rw [R.zeroCartanProjection_inclusion]
      rfl
    rwa [hform] at hExt
  · exact R.isCartanRoot_zeroCartanRootRestriction hI ht

include h₀ in
theorem positiveRootsOfForm_zeroCartanFullSlice (ht : R.IsCartanSubalgebra t)
    (lam : t →ₗ[ℝ] ℂ) :
    (S).positiveRootsOfForm t₀ (res lam) = res '' R.positiveRootsOfForm t lam := by
  have hr : Function.Surjective res := fun β =>
    ⟨β.comp (R.zeroCartanProjection hI ht), R.zeroCartanRootRestriction_comp_projection hI ht β⟩
  ext β
  obtain ⟨α, rfl⟩ := hr β
  have hres : Function.Injective res := by
    intro α₁ α₂ he
    ext X
    obtain ⟨Y, rfl⟩ := (R.zeroCartanFullSliceEquiv hI h₀ t).surjective X
    exact congrArg (fun γ : t₀ →ₗ[ℝ] ℂ => γ Y) he
  have hmem : res α ∈ res '' R.positiveRootsOfForm t lam ↔
      α ∈ R.positiveRootsOfForm t lam := by
    constructor
    · rintro ⟨γ, hγ, he⟩
      rwa [hres he] at hγ
    · exact fun hα => ⟨α, hα, rfl⟩
  rw [hmem]
  constructor
  · rintro ⟨hroot, hpos⟩
    have hroot' := (R.isRoot_zeroCartanFullSlice_iff hI h₀ t ht α).mp hroot
    exact ⟨hroot', (R.rootPairing_zeroCartanRootRestriction hI ht lam hroot') ▸ hpos⟩
  · rintro ⟨hroot, hpos⟩
    exact ⟨(R.isRoot_zeroCartanFullSlice_iff hI h₀ t ht α).mpr hroot,
      (R.rootPairing_zeroCartanRootRestriction hI ht lam hroot).symm ▸ hpos⟩

include h₀ in
theorem isHarishChandraParameter_zeroCartanFullSlice [ConnectedSpace G]
    (ht : R.IsCartanSubalgebra t) {lam : t →ₗ[ℝ] ℂ} (hLam : R.IsHarishChandraParameter t lam) :
    (S).IsHarishChandraParameter t₀ (res lam) := by
  obtain ⟨Δ, ⟨X, hX, rfl⟩, hDom, ξ, hξc, hξ⟩ := hLam
  let E := R.zeroCartanFullSliceEquiv hI h₀ t
  let X₀ := E.symm X
  have hres : Function.Surjective res := fun β =>
    ⟨β.comp (R.zeroCartanProjection hI ht), R.zeroCartanRootRestriction_comp_projection hI ht β⟩
  have hroot (α : t →ₗ[ℝ] ℂ) :
      (S).IsRoot t₀ (res α) ↔ R.IsRoot t α := R.isRoot_zeroCartanFullSlice_iff hI h₀ t ht α
  have hval (α : t →ₗ[ℝ] ℂ) : res α X₀ = α X := congrArg α (E.apply_symm_apply X)
  have hΔ : res '' R.positiveRootsOf t X = (S).positiveRootsOf t₀ X₀ := by
    ext β
    constructor
    · rintro ⟨α, ⟨hα, hpos⟩, rfl⟩
      exact ⟨(hroot α).mpr hα, (hval α).symm ▸ hpos⟩
    · obtain ⟨α, rfl⟩ := hres β
      rintro ⟨hα, hpos⟩
      exact ⟨α, ⟨(hroot α).mp hα, hval α ▸ hpos⟩, rfl⟩
  let e := R.zeroCartanFullSliceGroupEquiv hI h₀ t ht
  refine ⟨_, ⟨X₀, ?_, hΔ⟩, ?_, ξ.comp e.toMonoidHom, hξc.comp e.continuous, ?_⟩
  · intro β hβ
    obtain ⟨α, rfl⟩ := hres β
    rw [hval]
    exact hX α ((hroot α).mp hβ)
  · rintro _ ⟨α, hα, rfl⟩
    rw [R.rootPairing_zeroCartanRootRestriction hI ht lam hα.1]
    exact hDom α hα
  · rw [R.rho_image_zeroCartanFullSlice hI h₀ t, ← map_sub]
    exact R.isCharacterDifferential_zeroCartanFullSlice hI h₀ t ht hξ

end Langlands.RealReductive.RealReductiveGroup
