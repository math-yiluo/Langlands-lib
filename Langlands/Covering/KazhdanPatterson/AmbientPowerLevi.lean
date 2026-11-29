import Langlands.Covering.KazhdanPatterson.GenuinePowerTensor

/-! # The determinant-power central product inside the covered Levi -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe uF uA

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (B : BlockShape r) (e : ℕ) (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- Insert the tuple of determinant-power blocks into the full linear group. -/
def blockPowerEmbedding : BlockPowerLevi B e F →* GeneralLinear r F :=
  (B.leviEmbedding F).comp (blockPowerInclusion B e)

/-- The full preimage of the blockwise determinant-power subgroup in the ambient cover. -/
def powerLeviPreimage : Subgroup σ.Extension :=
  (blockPowerEmbedding (F := F) B e).range.comap (projection σ)

theorem powerLeviPreimage_le_leviPreimage : powerLeviPreimage B e σ ≤ leviPreimage B σ := by
  rintro x ⟨y, hy⟩
  exact ⟨blockPowerInclusion B e y, hy⟩

/-- The coefficient inclusion in that full preimage. -/
def powerLeviCoefficientInclusion : A →* powerLeviPreimage B e σ :=
  (inl σ).codRestrict _ (fun a => by
    change projection σ (inl σ a) ∈ (blockPowerEmbedding (F := F) B e).range
    rw [NormalizedTwoCocycle.Extension.projection_inl]
    exact Subgroup.one_mem _)

variable (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c) σ
    (MonoidHom.id A) (B.leviEmbedding F))

/-- Restrict a cochain of the covered Levi to the blockwise power subgroup. -/
def restrictedBlockPowerMapData : NormalizedTwoCocycle.MapData (blockPowerLeviCocycle B e κ H c) σ
    (MonoidHom.id A) (blockPowerEmbedding B e) where
  cochain g := m.cochain (blockPowerInclusion B e g)
  equivariant _ _ := rfl
  compatible g h := by
    have hmap := m.compatible (blockPowerInclusion B e g) (blockPowerInclusion B e h)
    simpa only [blockPowerLeviCocycle, CentralTwoCocycle.pullback_apply, blockPowerEmbedding,
      MonoidHom.comp_apply, map_mul] using hmap

/-- The restricted block cocycle gives the actual determinant-power preimage. -/
noncomputable def blockPowerAmbientEquiv :
    (blockPowerLeviCocycle B e κ H c).Extension ≃* powerLeviPreimage B e σ := by
  let d := restrictedBlockPowerMapData B e σ κ H c m
  let f := d.toMonoidHom.codRestrict (powerLeviPreimage B e σ) (fun x => ⟨x.right, rfl⟩)
  apply MulEquiv.ofBijective f
  constructor
  · intro x y h
    have hi : Function.Injective (blockPowerEmbedding (F := F) B e) :=
      (B.leviEmbedding_injective F).comp (blockPowerInclusion_injective B e)
    exact d.injective Function.injective_id hi (congrArg Subtype.val h)
  · intro x
    obtain ⟨g, hg⟩ := x.property
    refine ⟨⟨x.val.left / d.cochain g, g⟩, Subtype.ext (NormalizedTwoCocycle.Extension.ext ?_ hg)⟩
    exact div_mul_cancel _ _

@[simp]
theorem blockPowerAmbientEquiv_right (x : (blockPowerLeviCocycle B e κ H c).Extension) :
    (blockPowerAmbientEquiv B e σ κ H c m x).val.right = blockPowerEmbedding B e x.right := rfl

@[simp]
theorem blockPowerAmbientEquiv_inl (a : A) :
    blockPowerAmbientEquiv B e σ κ H c m (inl (blockPowerLeviCocycle B e κ H c) a) =
      powerLeviCoefficientInclusion B e σ a := by
  apply Subtype.ext
  exact (restrictedBlockPowerMapData B e σ κ H c m).toMonoidHom_inl a

variable (hexp : ∀ a : A, a ^ e = 1)

/-- The product presentation for the actual determinant-power subgroup of the covered Levi. -/
noncomputable def ambientPowerCentralProductPresentation (hB : 0 < B.length) :
    CentralProductPresentation (fun i => inl (blockPowerFactorCocycle B e κ H c i))
      (powerLeviCoefficientInclusion B e σ) := by
  let d := blockPowerCentralProductPresentation B e κ H c hexp hB
  let f := blockPowerAmbientEquiv B e σ κ H c m
  refine {
    projection := f.toMonoidHom.comp d.projection
    surjective := f.surjective.comp d.surjective
    project_coefficients := fun a => ?_
    kernel_coefficients := fun x hx => ?_ }
  · change f (d.projection (fun i => inl (blockPowerFactorCocycle B e κ H c i) (a i))) = _
    rw [d.project_coefficients, blockPowerAmbientEquiv_inl]
  · have hfx : f (d.projection x) = 1 := MonoidHom.mem_ker.mp hx
    have hdx : x ∈ d.projection.ker := MonoidHom.mem_ker.mpr (f.injective (hfx.trans (map_one f).symm))
    exact d.kernel_coefficients x hdx

end Langlands.KazhdanPatterson
