import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterStatement
import Langlands.Representation.RealReductive.ZeroReductiveInnerType

/-!
# Elliptic Cartan subalgebras and compact Cartan subalgebras of `⁰𝔤`
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-! ## `𝔞_G`, `𝔨` and an elliptic Cartan subalgebra -/

/-- Elements of `𝔞_G` have bracket `0` with every element of `𝔤`. -/
theorem lie_eq_zero_of_mem_lieSplitComponent_left {Z : R.lieAlgebra}
    (hZ : Z ∈ R.lieSplitComponent) (Y : R.lieAlgebra) : ⁅Z, Y⁆ = 0 := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, ZeroMemClass.coe_zero,
    sub_eq_zero]
  exact (R.commute_of_mem_lieSplitComponent hZ Y).eq

variable {R} in
/-- **`𝔞_G` lies in every Cartan subalgebra**: a central element normalizes `𝔥`, and `𝔥` is
self-normalizing. -/
theorem lieSplitComponent_le_of_isCartanSubalgebra {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔥 : R.IsCartanSubalgebra 𝔥) : R.lieSplitComponent ≤ 𝔥.toSubmodule := by
  intro Z hZ
  have hn : Z ∈ 𝔥.normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro Y _
    rw [R.lie_eq_zero_of_mem_lieSplitComponent_left hZ Y]
    exact 𝔥.zero_mem
  have hs : 𝔥.normalizer = 𝔥 := h𝔥.self_normalizing
  rw [hs] at hn
  exact hn

variable {R} in
/-- **`𝔥 ∩ 𝔭 = 𝔞_G`** for a θ-stable Cartan subalgebra of split rank `0`. -/
theorem inf_pSpace_eq_lieSplitComponent {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔥 : R.IsEllipticCartan 𝔥) : 𝔥.toSubmodule ⊓ R.pSpace = R.lieSplitComponent := by
  have hle : R.lieSplitComponent ≤ 𝔥.toSubmodule ⊓ R.pSpace :=
    le_inf (lieSplitComponent_le_of_isCartanSubalgebra h𝔥.1.1) fun _ hZ => hZ.1
  have hrank : Module.finrank ℝ ↥(𝔥.toSubmodule ⊓ R.pSpace) -
      Module.finrank ℝ R.lieSplitComponent = 0 := h𝔥.2
  exact (Submodule.eq_of_le_of_finrank_le hle (Nat.sub_eq_zero_iff_le.mp hrank)).symm

/-- **`𝔨 ⊆ ⁰𝔤`**: an element of `𝔨` is orthogonal to `𝔞_G` for the trace form. -/
theorem realKAlgebra_le_lieZeroGroup : R.realKAlgebra.toSubmodule ≤ R.lieZeroGroup := by
  intro X hX
  apply R.orthogonal_lieSplitComponent_le_lieZeroGroup
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro Z hZ
  have hZd : R.dagger (Z : 𝔸) = Z := hZ.1
  have hXd : R.dagger (X : 𝔸) = -(X : 𝔸) := hX
  change involutionTraceForm R.dagger (Z : 𝔸) (X : 𝔸) = 0
  rw [involutionTraceForm_apply, hZd, hXd, (R.commute_of_mem_lieSplitComponent hZ X).eq,
    neg_mul, map_neg, add_neg_cancel]

variable {R} in
/-- `θ Y ∈ 𝔥` for `Y` in a θ-stable Cartan subalgebra `𝔥`. -/
theorem lieCartan_mem_of_isThetaStableCartan {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔥 : R.IsThetaStableCartan 𝔥) {Y : R.lieAlgebra} (hY : Y ∈ 𝔥) : R.lieCartan Y ∈ 𝔥 := by
  have h : R.lieCartan Y ∈ 𝔥.toSubmodule.map R.lieCartan := Submodule.mem_map_of_mem hY
  rw [h𝔥.2] at h
  exact h

variable (hR : R.IsInnerType)

include hR in
/-- **`𝔥 ∩ ⁰𝔤 ⊆ 𝔨`** for a θ-stable Cartan subalgebra `𝔥` of split rank `0`: the
`𝔭`-component `½ (Y − θ Y)` of `Y ∈ 𝔥` lies in `𝔥 ∩ 𝔭 = 𝔞_G`, and for `Y ∈ ⁰𝔤` also in
`⁰𝔤`, so it vanishes. -/
theorem mem_realKAlgebra_of_mem_lieZeroGroup {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔥 : R.IsEllipticCartan 𝔥) {Y : R.lieAlgebra} (hY : Y ∈ 𝔥) (hY0 : Y ∈ R.lieZeroGroup) :
    Y ∈ R.realKAlgebra := by
  have hθ := lieCartan_mem_of_isThetaStableCartan h𝔥.1 hY
  set Yk : R.lieAlgebra := (2⁻¹ : ℝ) • (Y + R.lieCartan Y) with hYk_def
  set Yp : R.lieAlgebra := (2⁻¹ : ℝ) • (Y - R.lieCartan Y) with hYp_def
  have hYk : Yk ∈ R.realKAlgebra := by
    rw [mem_realKAlgebra, hYk_def, SetLike.val_smul, AddMemClass.coe_add, coe_lieCartan,
      R.dagger.apply_smul, R.dagger.apply_add, map_neg, R.dagger.apply_apply]
    module
  have hYp_p : Yp ∈ R.pSpace := by
    rw [mem_pSpace, hYp_def, SetLike.val_smul, AddSubgroupClass.coe_sub, coe_lieCartan,
      R.dagger.apply_smul, map_sub, map_neg, R.dagger.apply_apply]
    module
  have hYp_h : Yp ∈ 𝔥 := 𝔥.smul_mem _ (𝔥.sub_mem hY hθ)
  have hYp_a : Yp ∈ R.lieSplitComponent := by
    rw [← inf_pSpace_eq_lieSplitComponent h𝔥]
    exact ⟨hYp_h, hYp_p⟩
  have hsum : Y = Yk + Yp := by
    rw [hYk_def, hYp_def, ← smul_add]
    module
  have hYp0 : Yp ∈ R.lieZeroGroup := by
    have h : Yp = Y - Yk := by rw [hsum]; abel
    rw [h]
    exact R.lieZeroGroup.sub_mem hY0 (R.realKAlgebra_le_lieZeroGroup hYk)
  rw [hsum, R.eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup hR hYp_a hYp0, add_zero]
  exact hYk

/-- The `𝔞_G`-component of an element of `⁰𝔤` vanishes. -/
theorem lieSplitProjection_zeroLieInclusion (X : (R.zeroReductive hR).lieAlgebra) :
    R.lieSplitProjection (R.zeroLieInclusion hR X) = 0 := by
  have h1 := R.sub_lieSplitProjection_mem_lieZeroGroup (R.zeroLieInclusion hR X)
  have h2 := R.zeroLieInclusion_mem_lieZeroGroup hR X
  have h3 : (R.lieSplitProjection (R.zeroLieInclusion hR X) : R.lieAlgebra) ∈ R.lieZeroGroup := by
    have h := R.lieZeroGroup.sub_mem h2 h1
    rwa [sub_sub_cancel] at h
  apply Subtype.ext
  exact R.eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup hR
    (R.lieSplitProjection _).property h3

/-- The projection `𝔤 → ⁰𝔤` is a left inverse of the inclusion. -/
theorem lieZeroProjection_zeroLieInclusion (X : (R.zeroReductive hR).lieAlgebra) :
    R.lieZeroProjection hR (R.zeroLieInclusion hR X) = X := by
  apply R.zeroLieInclusion_injective hR
  have h := R.zeroLieInclusion_lieZeroProjection_add hR (R.zeroLieInclusion hR X)
  rwa [R.lieSplitProjection_zeroLieInclusion hR X, ZeroMemClass.coe_zero, add_zero] at h

/-! ## The compact Cartan subalgebra `𝔥 ∩ ⁰𝔤` of `⁰𝔤` -/

variable {R} in
/-- `𝔤 = ⁰𝔤 + 𝔞_G` restricts to a Cartan subalgebra `𝔥`: the `⁰𝔤`-component of `Y ∈ 𝔥` lies
in `𝔥 ∩ ⁰𝔤`. -/
theorem lieZeroProjection_mem_comap {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔥 : R.IsCartanSubalgebra 𝔥) {Y : R.lieAlgebra} (hY : Y ∈ 𝔥) :
    R.lieZeroProjection hR Y ∈ 𝔥.comap (R.zeroLieInclusion hR) := by
  rw [LieSubalgebra.mem_comap]
  have h := R.zeroLieInclusion_lieZeroProjection_add hR Y
  have hZ : (R.lieSplitProjection Y : R.lieAlgebra) ∈ 𝔥 :=
    lieSplitComponent_le_of_isCartanSubalgebra h𝔥 (R.lieSplitProjection Y).property
  rw [eq_sub_of_add_eq h]
  exact 𝔥.sub_mem hY hZ

/-- **The inclusion `𝔥 ∩ ⁰𝔤 → 𝔥`** as a morphism of real Lie algebras. -/
def comapZeroLieInclusion (𝔥 : LieSubalgebra ℝ R.lieAlgebra) :
    𝔥.comap (R.zeroLieInclusion hR) →ₗ⁅ℝ⁆ 𝔥 where
  toFun X := ⟨R.zeroLieInclusion hR X, X.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

@[simp] theorem coe_comapZeroLieInclusion (𝔥 : LieSubalgebra ℝ R.lieAlgebra)
    (X : 𝔥.comap (R.zeroLieInclusion hR)) :
    (((R.comapZeroLieInclusion hR 𝔥 X : 𝔥) : R.lieAlgebra) : 𝔸) =
      ((X : (R.zeroReductive hR).lieAlgebra) : 𝔸) :=
  rfl

theorem comapZeroLieInclusion_injective (𝔥 : LieSubalgebra ℝ R.lieAlgebra) :
    Function.Injective (R.comapZeroLieInclusion hR 𝔥) := fun _ _ h =>
  Subtype.ext (Subtype.ext (congrArg (fun Z : 𝔥 => ((Z : R.lieAlgebra) : 𝔸)) h))

variable {R} in
/-- **`𝔥 ∩ ⁰𝔤` is a compact Cartan subalgebra of `⁰𝔤`** for a θ-stable Cartan subalgebra `𝔥`
of split rank `0`: it is nilpotent as a subalgebra of `𝔥`, self-normalizing because
`𝔤 = ⁰𝔤 + 𝔞_G` with `𝔞_G` central, and contained in `𝔨`
(`mem_realKAlgebra_of_mem_lieZeroGroup`). -/
theorem isCompactCartan_comap {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsEllipticCartan 𝔥) :
    (R.zeroReductive hR).IsCompactCartan (𝔥.comap (R.zeroLieInclusion hR)) := by
  have hC : 𝔥.IsCartanSubalgebra := h𝔥.1.1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact Function.Injective.lieAlgebra_isNilpotent (R := ℝ)
      (R.comapZeroLieInclusion_injective hR 𝔥)
  · apply le_antisymm _ (LieSubalgebra.le_normalizer _)
    intro X hX
    rw [LieSubalgebra.mem_normalizer_iff] at hX
    rw [LieSubalgebra.mem_comap]
    have hs : 𝔥.normalizer = 𝔥 := hC.self_normalizing
    rw [← hs, LieSubalgebra.mem_normalizer_iff]
    intro Y hY
    have h := R.zeroLieInclusion_lieZeroProjection_add hR Y
    have hm := hX _ (lieZeroProjection_mem_comap hR hC hY)
    rw [LieSubalgebra.mem_comap] at hm
    rw [← h, lie_add, ← LieHom.map_lie, ← lie_skew (R.zeroLieInclusion hR X),
      R.lie_eq_zero_of_mem_lieSplitComponent_left (R.lieSplitProjection Y).property, neg_zero,
      add_zero]
    exact hm
  · intro X hX
    rw [LieSubalgebra.mem_comap] at hX
    have hk := R.mem_realKAlgebra_of_mem_lieZeroGroup hR h𝔥 hX
      (R.zeroLieInclusion_mem_lieZeroGroup hR X)
    rw [mem_realKAlgebra] at hk ⊢
    rw [zeroReductive_dagger]
    exact hk

variable {R} in
/-- **The projection `𝔥 → 𝔥 ∩ ⁰𝔤`** along `𝔞_G`, for a Cartan subalgebra `𝔥`: `Y` goes to its
`⁰𝔤`-component (`lieZeroProjection_mem_comap`). -/
def comapZeroProjection {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsCartanSubalgebra 𝔥) :
    𝔥 →ₗ[ℝ] 𝔥.comap (R.zeroLieInclusion hR) where
  toFun Y := ⟨R.lieZeroProjection hR (Y : R.lieAlgebra),
    lieZeroProjection_mem_comap hR h𝔥 Y.property⟩
  map_add' Y Y' := Subtype.ext (map_add (R.lieZeroProjection hR) (Y : R.lieAlgebra) Y')
  map_smul' c Y := Subtype.ext (map_smul (R.lieZeroProjection hR) c (Y : R.lieAlgebra))

variable {R} in
@[simp] theorem coe_comapZeroProjection {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔥 : R.IsCartanSubalgebra 𝔥) (Y : 𝔥) :
    ((R.comapZeroProjection hR h𝔥 Y : 𝔥.comap (R.zeroLieInclusion hR)) :
      (R.zeroReductive hR).lieAlgebra) = R.lieZeroProjection hR (Y : R.lieAlgebra) :=
  rfl

variable {R} in
/-- The projection `𝔥 → 𝔥 ∩ ⁰𝔤` is a left inverse of the inclusion. -/
theorem comapZeroProjection_comapZeroLieInclusion {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔥 : R.IsCartanSubalgebra 𝔥) (X : 𝔥.comap (R.zeroLieInclusion hR)) :
    R.comapZeroProjection hR h𝔥 (R.comapZeroLieInclusion hR 𝔥 X) = X :=
  Subtype.ext (R.lieZeroProjection_zeroLieInclusion hR X)

/-! ## Roots of `𝔥` and of `𝔥 ∩ ⁰𝔤` -/

variable {R} in
/-- For `Z ∈ 𝔞_G`, `a ⊗ Z` has bracket `0` with every element of `𝔤_ℂ`. -/
theorem lie_tmul_eq_zero_of_mem_lieSplitComponent {Z : R.lieAlgebra}
    (hZ : Z ∈ R.lieSplitComponent) (a : ℂ) (V : R.complexLieAlgebra) :
    ⁅a ⊗ₜ[ℝ] Z, V⁆ = 0 := by
  induction V using TensorProduct.inductionOn with
  | tmul b W =>
    rw [LieAlgebra.ExtendScalars.bracket_tmul, R.lie_eq_zero_of_mem_lieSplitComponent_left hZ W,
      TensorProduct.tmul_zero]
  | add W W' hW hW' => rw [LieRing.lie_add, hW, hW', add_zero]

/-- `[1 ⊗ Y, V] = [1 ⊗ Y₀, V]` in `𝔤_ℂ`, where `Y₀ ∈ ⁰𝔤` is the `⁰𝔤`-component of `Y ∈ 𝔤`:
the `𝔞_G`-component of `Y` is central. -/
theorem lie_tmul_eq_lie_complexZeroLieInclusion (Y : R.lieAlgebra) (V : R.complexLieAlgebra) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, V⁆ =
      ⁅R.complexZeroLieInclusion hR ((1 : ℂ) ⊗ₜ[ℝ] R.lieZeroProjection hR Y), V⁆ := by
  conv_lhs => rw [← R.zeroLieInclusion_lieZeroProjection_add hR Y]
  rw [TensorProduct.tmul_add, LieRing.add_lie,
    lie_tmul_eq_zero_of_mem_lieSplitComponent (R.lieSplitProjection Y).property, add_zero,
    complexZeroLieInclusion_tmul]

variable {R} in
/-- **Restriction of roots**: the restriction to `𝔥 ∩ ⁰𝔤` of a root of a Cartan subalgebra `𝔥`
of `𝔤` is a root of `𝔥 ∩ ⁰𝔤` in `⁰𝔤`. A root vector `V` of `α` is `α(Y₀)⁻¹ [1 ⊗ Y₀, V]` with
`α(Y₀) ≠ 0`, hence lies in the image of `⁰𝔤_ℂ`, and `α` vanishes on the central `𝔞_G`. -/
theorem isRoot_comp_comapZeroLieInclusion {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔥 : R.IsCartanSubalgebra 𝔥) {α : 𝔥 →ₗ[ℝ] ℂ} (hα : R.IsCartanRoot 𝔥 α) :
    (R.zeroReductive hR).IsRoot (𝔥.comap (R.zeroLieInclusion hR))
      (α ∘ₗ (R.comapZeroLieInclusion hR 𝔥).toLinearMap) := by
  obtain ⟨hα0, hV⟩ := hα
  obtain ⟨V, hVm, hV0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  rw [mem_cartanRootSpace] at hVm
  have hαq : ∀ Y : 𝔥, α Y = α (R.comapZeroLieInclusion hR 𝔥 (R.comapZeroProjection hR h𝔥 Y)) := by
    intro Y
    have h1 := hVm Y
    have h2 := hVm (R.comapZeroLieInclusion hR 𝔥 (R.comapZeroProjection hR h𝔥 Y))
    rw [R.lie_tmul_eq_lie_complexZeroLieInclusion hR, complexZeroLieInclusion_tmul] at h1
    exact smul_left_injective ℂ hV0 (h1.symm.trans h2)
  refine ⟨fun h0 => hα0 (LinearMap.ext fun Y => ?_), ?_⟩
  · rw [hαq Y, LinearMap.zero_apply]
    exact LinearMap.congr_fun h0 (R.comapZeroProjection hR h𝔥 Y)
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : 𝔥, α Y₀ ≠ 0 := by
    by_contra! h
    exact hα0 (LinearMap.ext h)
  obtain ⟨V₀, hc⟩ := R.exists_sub_complexZeroLieInclusion_mem_center hR V
  have hbr : ∀ U, ⁅R.complexZeroLieInclusion hR U, V⁆ =
      ⁅R.complexZeroLieInclusion hR U, R.complexZeroLieInclusion hR V₀⁆ := by
    intro U
    have h := (LieModule.mem_maxTrivSubmodule ℂ _ _ _).mp hc (R.complexZeroLieInclusion hR U)
    rwa [lie_sub, sub_eq_zero] at h
  set W := (α Y₀)⁻¹ • ⁅(1 : ℂ) ⊗ₜ[ℝ] R.lieZeroProjection hR Y₀, V₀⁆ with hW
  have hκW : R.complexZeroLieInclusion hR W = V := by
    rw [hW, map_smul, complexZeroLieInclusion_lie, ← hbr,
      ← R.lie_tmul_eq_lie_complexZeroLieInclusion hR (Y₀ : R.lieAlgebra) V, hVm Y₀, smul_smul,
      inv_mul_cancel₀ hY₀, one_smul]
  rw [Submodule.ne_bot_iff]
  refine ⟨W, ?_, fun h => hV0 (by rw [← hκW, h, map_zero])⟩
  rw [mem_rootSpace]
  intro X
  apply R.complexZeroLieInclusion_injective hR
  rw [complexZeroLieInclusion_lie, hκW, map_smul, hκW, complexZeroLieInclusion_tmul]
  exact hVm (R.comapZeroLieInclusion hR 𝔥 X)

variable {R} in
/-- **Extension of roots**: a root `α'` of `𝔥 ∩ ⁰𝔤` in `⁰𝔤` extends, by `0` on `𝔞_G`, to a
root `α' ∘ q` of `𝔥` in `𝔤`, where `q : 𝔥 → 𝔥 ∩ ⁰𝔤` is the projection along `𝔞_G`; the image
in `𝔤_ℂ` of a root vector of `α'` is a root vector of `α' ∘ q`. -/
theorem isCartanRoot_comp_comapZeroProjection {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔥 : R.IsCartanSubalgebra 𝔥) {α' : 𝔥.comap (R.zeroLieInclusion hR) →ₗ[ℝ] ℂ}
    (hα' : (R.zeroReductive hR).IsRoot (𝔥.comap (R.zeroLieInclusion hR)) α') :
    R.IsCartanRoot 𝔥 (α' ∘ₗ R.comapZeroProjection hR h𝔥) := by
  obtain ⟨hα0, hV⟩ := hα'
  obtain ⟨V, hVm, hV0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  rw [mem_rootSpace] at hVm
  refine ⟨fun h0 => hα0 (LinearMap.ext fun X => ?_), ?_⟩
  · have h := LinearMap.congr_fun h0 (R.comapZeroLieInclusion hR 𝔥 X)
    rwa [LinearMap.comp_apply, comapZeroProjection_comapZeroLieInclusion] at h
  rw [Submodule.ne_bot_iff]
  refine ⟨R.complexZeroLieInclusion hR V, ?_, fun h => hV0 ?_⟩
  · rw [mem_cartanRootSpace]
    intro Y
    rw [R.lie_tmul_eq_lie_complexZeroLieInclusion hR, ← complexZeroLieInclusion_lie, ← map_smul]
    exact congrArg (R.complexZeroLieInclusion hR) (hVm (R.comapZeroProjection hR h𝔥 Y))
  · apply R.complexZeroLieInclusion_injective hR
    rw [h, map_zero]

/-! ## Coroot vectors on a subalgebra of `𝔨` -/

/-- `−Tr(L_{X X}) > 0` for a nonzero `X ∈ 𝔨`: here `X† = −X`, and `†` is positive. -/
theorem neg_traceForm_self_pos {X : R.lieAlgebra} (hX : X ∈ R.realKAlgebra) (hX0 : X ≠ 0) :
    0 < -traceForm (X : 𝔸) (X : 𝔸) := by
  have hXd : R.dagger (X : 𝔸) = -(X : 𝔸) := R.mem_realKAlgebra.mp hX
  have h := R.dagger_isPositive (X : 𝔸) fun h => hX0 (Subtype.ext h)
  rw [hXd, neg_mul, ← regularTrace_apply, map_neg] at h
  exact h

section Coroots

variable (𝔟 : LieSubalgebra ℝ R.lieAlgebra)

/-- The linear map `H ↦ (X ↦ −Tr(L_{H X}))` from a subalgebra `𝔟` of `𝔤` to its dual. -/
def negTraceFormDual : 𝔟 →ₗ[ℝ] Module.Dual ℝ 𝔟 :=
  LinearMap.mk₂ ℝ
    (fun H X : 𝔟 => -regularTrace 𝔸 (((H : R.lieAlgebra) : 𝔸) * ((X : R.lieAlgebra) : 𝔸)))
    (fun H₁ H₂ X => by simp only [AddMemClass.coe_add, add_mul, map_add, neg_add])
    (fun c H X => by simp only [SetLike.val_smul, smul_mul_assoc, map_smul, smul_eq_mul, mul_neg])
    (fun H X₁ X₂ => by simp only [AddMemClass.coe_add, mul_add, map_add, neg_add])
    (fun c H X => by simp only [SetLike.val_smul, mul_smul_comm, map_smul, smul_eq_mul, mul_neg])

theorem negTraceFormDual_apply (H X : 𝔟) :
    R.negTraceFormDual 𝔟 H X = -traceForm ((H : R.lieAlgebra) : 𝔸) ((X : R.lieAlgebra) : 𝔸) :=
  rfl

/-- `H` is a coroot vector of `α` exactly when `X ↦ −Tr(L_{H X})` is `Im ∘ α`. -/
theorem isCorootVector_iff {α : 𝔟 →ₗ[ℝ] ℂ} {H : 𝔟} :
    R.IsCorootVector 𝔟 α H ↔ R.negTraceFormDual 𝔟 H = Complex.imLm ∘ₗ α :=
  ⟨fun h => LinearMap.ext h, fun h X => LinearMap.congr_fun h X⟩

variable {𝔟} (h𝔟 : 𝔟 ≤ R.realKAlgebra)
include h𝔟

/-- For `𝔟 ⊆ 𝔨`, `H ↦ (X ↦ −Tr(L_{H X}))` is injective: `−Tr(L_{H H}) > 0` for `H ≠ 0`. -/
theorem negTraceFormDual_injective : Function.Injective (R.negTraceFormDual 𝔟) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro H hH
  by_contra hne
  have h0 : (H : R.lieAlgebra) ≠ 0 := fun h => hne (Subtype.ext h)
  have hpos := R.neg_traceForm_self_pos (h𝔟 H.property) h0
  have h1 : R.negTraceFormDual 𝔟 H H = 0 := by rw [hH, LinearMap.zero_apply]
  rw [negTraceFormDual_apply] at h1
  exact hpos.ne' h1

/-- For `𝔟 ⊆ 𝔨`, **every form `α` on `𝔟` has a coroot vector**: `−Tr(L_{H X})` is positive
definite on `𝔟`. -/
theorem exists_isCorootVector (α : 𝔟 →ₗ[ℝ] ℂ) : ∃ H, R.IsCorootVector 𝔟 α H := by
  obtain ⟨H, hH⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp (R.negTraceFormDual_injective h𝔟) (Complex.imLm ∘ₗ α)
  exact ⟨H, (R.isCorootVector_iff 𝔟).mpr hH⟩

/-- For `𝔟 ⊆ 𝔨`, `corootVector α` is the unique coroot vector of `α`. -/
theorem corootVector_eq {α : 𝔟 →ₗ[ℝ] ℂ} {H : 𝔟} (hH : R.IsCorootVector 𝔟 α H) :
    R.corootVector 𝔟 α = H := by
  apply R.negTraceFormDual_injective h𝔟
  rw [(R.isCorootVector_iff 𝔟).mp (R.isCorootVector_corootVector 𝔟 ⟨H, hH⟩),
    (R.isCorootVector_iff 𝔟).mp hH]

theorem corootVector_add (α β : 𝔟 →ₗ[ℝ] ℂ) :
    R.corootVector 𝔟 (α + β) = R.corootVector 𝔟 α + R.corootVector 𝔟 β := by
  apply R.corootVector_eq h𝔟
  rw [isCorootVector_iff, map_add,
    (R.isCorootVector_iff 𝔟).mp (R.isCorootVector_corootVector 𝔟 (R.exists_isCorootVector h𝔟 α)),
    (R.isCorootVector_iff 𝔟).mp (R.isCorootVector_corootVector 𝔟 (R.exists_isCorootVector h𝔟 β)),
    LinearMap.comp_add]

theorem corootVector_neg (α : 𝔟 →ₗ[ℝ] ℂ) :
    R.corootVector 𝔟 (-α) = -R.corootVector 𝔟 α := by
  apply R.corootVector_eq h𝔟
  rw [isCorootVector_iff, map_neg,
    (R.isCorootVector_iff 𝔟).mp (R.isCorootVector_corootVector 𝔟 (R.exists_isCorootVector h𝔟 α)),
    LinearMap.comp_neg]

/-- For `𝔟 ⊆ 𝔨`, `⟨λ, α + β⟩ = ⟨λ, α⟩ + ⟨λ, β⟩`. -/
theorem rootPairing_add (lam α β : 𝔟 →ₗ[ℝ] ℂ) :
    R.rootPairing 𝔟 lam (α + β) = R.rootPairing 𝔟 lam α + R.rootPairing 𝔟 lam β := by
  simp only [rootPairing, R.corootVector_add h𝔟, map_add, Complex.add_im]

/-- For `𝔟 ⊆ 𝔨`, `⟨λ, −α⟩ = −⟨λ, α⟩`. -/
theorem rootPairing_neg (lam α : 𝔟 →ₗ[ℝ] ℂ) :
    R.rootPairing 𝔟 lam (-α) = -R.rootPairing 𝔟 lam α := by
  simp only [rootPairing, R.corootVector_neg h𝔟, map_neg, Complex.neg_im]

end Coroots

/-! ## Positive systems -/

variable {R} in
/-- **Positive systems of `𝔥` from a regular form on `𝔥 ∩ ⁰𝔤`.** Let `𝔥` be a θ-stable Cartan
subalgebra of `𝔤` of split rank `0` that has a positive system `P`, and `λ` a regular form on
the compact Cartan subalgebra `𝔱 = 𝔥 ∩ ⁰𝔤` of `⁰𝔤`. Then the roots `α` of `𝔥` with
`⟨λ, α|_𝔱⟩ > 0` form a positive system `P₀` of `𝔥`, and the positive system of `λ` consists of
the restrictions to `𝔱` of the roots in `P₀`. -/
theorem exists_isCartanPositiveSystem_comap {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
    (h𝔥 : R.IsEllipticCartan 𝔥) {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem 𝔥 P)
    {lam : 𝔥.comap (R.zeroLieInclusion hR) →ₗ[ℝ] ℂ}
    (hlam : (R.zeroReductive hR).IsRegularParameter (𝔥.comap (R.zeroLieInclusion hR)) lam) :
    ∃ P₀ : Finset (𝔥 →ₗ[ℝ] ℂ), R.IsCartanPositiveSystem 𝔥 P₀ ∧
      ∀ α' : 𝔥.comap (R.zeroLieInclusion hR) →ₗ[ℝ] ℂ,
        α' ∈ (R.zeroReductive hR).positiveRootsOfForm (𝔥.comap (R.zeroLieInclusion hR)) lam ↔
          ∃ α ∈ P₀, ∀ (X : 𝔥.comap (R.zeroLieInclusion hR)) (Y : 𝔥),
            ((X : (R.zeroReductive hR).lieAlgebra) : 𝔸) = ((Y : R.lieAlgebra) : 𝔸) →
              α' X = α Y := by
  classical
  have hC : R.IsCartanSubalgebra 𝔥 := h𝔥.1.1
  have hK := (isCompactCartan_comap hR h𝔥).2
  set j := (R.comapZeroLieInclusion hR 𝔥).toLinearMap with hj
  set p : (𝔥 →ₗ[ℝ] ℂ) → ℝ := fun α =>
    (R.zeroReductive hR).rootPairing (𝔥.comap (R.zeroLieInclusion hR)) lam (α ∘ₗ j) with hp
  have hp_neg : ∀ α, p (-α) = -p α := fun α => by
    simp only [hp, LinearMap.neg_comp]
    exact rootPairing_neg _ hK _ _
  have hp_add : ∀ α β, p (α + β) = p α + p β := fun α β => by
    simp only [hp, LinearMap.add_comp]
    exact rootPairing_add _ hK _ _ _
  have hroot_neg : ∀ α, R.IsCartanRoot 𝔥 α → R.IsCartanRoot 𝔥 (-α) := fun α h => by
    rw [hP.1] at h ⊢
    rw [neg_neg]
    exact h.symm
  have hmem : ∀ α, α ∈ P ∪ P.image Neg.neg ↔ R.IsCartanRoot 𝔥 α := fun α => by
    rw [hP.1, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (h | ⟨β, hβ, rfl⟩)
      · exact Or.inl h
      · right
        rwa [neg_neg]
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨-α, h, neg_neg α⟩
  have hp_ne : ∀ α, R.IsCartanRoot 𝔥 α → p α ≠ 0 := fun α h =>
    hlam _ (isRoot_comp_comapZeroLieInclusion hR hC h)
  refine ⟨(P ∪ P.image Neg.neg).filter (fun α => 0 < p α),
    ⟨fun α => ?_, fun α hα hα' => ?_, fun α hα β hβ hαβ => ?_⟩, fun α' => ?_⟩
  · simp only [Finset.mem_filter, hmem]
    constructor
    · intro h
      rcases lt_or_gt_of_ne (hp_ne α h) with hlt | hgt
      · right
        exact ⟨hroot_neg α h, by rw [hp_neg]; linarith⟩
      · left
        exact ⟨h, hgt⟩
    · rintro (⟨h, -⟩ | ⟨h, -⟩)
      · exact h
      · simpa using hroot_neg _ h
  · simp only [Finset.mem_filter] at hα hα'
    rw [hp_neg] at hα'
    linarith [hα.2, hα'.2]
  · simp only [Finset.mem_filter, hmem] at hα hβ ⊢
    exact ⟨hαβ, by rw [hp_add]; linarith [hα.2, hβ.2]⟩
  · simp only [positiveRootsOfForm, Set.mem_ofPred_eq, Finset.mem_filter, hmem]
    constructor
    · rintro ⟨hroot, hpos⟩
      have he : (α' ∘ₗ R.comapZeroProjection hR hC) ∘ₗ j = α' := LinearMap.ext fun X => by
        rw [hj, LinearMap.comp_apply, LinearMap.comp_apply, LieHom.coe_toLinearMap,
          comapZeroProjection_comapZeroLieInclusion]
      refine ⟨α' ∘ₗ R.comapZeroProjection hR hC,
        ⟨isCartanRoot_comp_comapZeroProjection hR hC hroot, ?_⟩, ?_⟩
      · change 0 < (R.zeroReductive hR).rootPairing (𝔥.comap (R.zeroLieInclusion hR)) lam
          ((α' ∘ₗ R.comapZeroProjection hR hC) ∘ₗ j)
        rw [he]
        exact hpos
      · intro X Y hXY
        have hY : Y = R.comapZeroLieInclusion hR 𝔥 X := Subtype.ext (Subtype.ext hXY.symm)
        rw [hY, LinearMap.comp_apply, comapZeroProjection_comapZeroLieInclusion]
    · rintro ⟨α, ⟨hroot, hpos⟩, hα⟩
      have he : α' = α ∘ₗ j := LinearMap.ext fun X => hα X (R.comapZeroLieInclusion hR 𝔥 X) rfl
      rw [he]
      exact ⟨isRoot_comp_comapZeroLieInclusion hR hC hroot, hpos⟩

end Langlands.RealReductive.RealReductiveGroup
