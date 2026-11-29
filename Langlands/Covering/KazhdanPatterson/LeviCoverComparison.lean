import Langlands.Covering.KazhdanPatterson.BlockCocycle
import Langlands.GroupTheory.ProductCocycleComparison

/-! # The block model and the ambient preimage of the Levi -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] trivialCoefficientAction

variable {r : ℕ} {F A : Type*} [Field F] [CommGroup A]
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)

/-- The full preimage of a standard Levi in the ambient cocycle extension. -/
def leviPreimage : Subgroup σ.Extension :=
  (B.leviEmbedding F).range.comap (projection σ)

variable (κ : ∀ i : Fin B.length, CentralTwoCocycle (GeneralLinear (B.size i) F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ) (hskew : ∀ a b, H b a = (H a b)⁻¹)
  (hwithin : ∀ (i : Fin B.length) (g h : GeneralLinear (B.size i) F),
    σ (B.leviEmbedding F (leviBlockInclusion B i g), B.leviEmbedding F (leviBlockInclusion B i h)) =
      (κ i).pointwiseMul (determinantTwist H c) (g, h))
  (hcross : ∀ (i j : Fin B.length), i ≠ j →
    ∀ (g : GeneralLinear (B.size i) F) (h : GeneralLinear (B.size j) F),
    σ (B.leviEmbedding F (leviBlockInclusion B i g), B.leviEmbedding F (leviBlockInclusion B j h)) /
      σ (B.leviEmbedding F (leviBlockInclusion B j h), B.leviEmbedding F (leviBlockInclusion B i g)) =
        H (determinant g) (determinant h) ^ (2 * c + 1))

/-- The block comparison cochain when all within-block factors and cross-block commutators agree. -/
def leviCoverMapData : NormalizedTwoCocycle.MapData (blockLeviCocycle B κ H c)
    σ (MonoidHom.id A) (B.leviEmbedding F) := by
  let τ := σ.pullback (B.leviEmbedding F)
  have hs (i : Fin B.length) (g h : GeneralLinear (B.size i) F) :
      blockLeviCocycle B κ H c (Pi.mulSingle i g, Pi.mulSingle i h) =
        τ (Pi.mulSingle i g, Pi.mulSingle i h) :=
    (blockLeviCocycle_single B κ H c i g h).trans (hwithin i g h).symm
  have hc (i j : Fin B.length) (hij : i ≠ j)
      (g : GeneralLinear (B.size i) F) (h : GeneralLinear (B.size j) F) :
      blockLeviCocycle B κ H c (Pi.mulSingle i g, Pi.mulSingle j h) /
        blockLeviCocycle B κ H c (Pi.mulSingle j h, Pi.mulSingle i g) =
        τ (Pi.mulSingle i g, Pi.mulSingle j h) / τ (Pi.mulSingle j h, Pi.mulSingle i g) :=
    (blockLeviCocycle_cross_ratio B κ H c hskew hij g h).trans (hcross i j hij g h).symm
  let d := CentralTwoCocycle.productComparisonMapData (blockLeviCocycle B κ H c) τ hs hc
  exact { cochain := d.cochain, equivariant := fun _ _ => rfl, compatible := d.compatible }

@[simp]
theorem leviCoverMapData_cochain_block (i : Fin B.length) (g : GeneralLinear (B.size i) F) :
    (leviCoverMapData B σ κ H c hskew hwithin hcross).cochain (leviBlockInclusion B i g) = 1 := by
  simp only [leviCoverMapData, leviBlockInclusion, MonoidHom.mulSingle_apply]
  apply CentralTwoCocycle.productComparisonMapData_cochain_mulSingle

/-- The block model is isomorphic to the full standard Levi preimage over the base embedding. -/
noncomputable def leviCoverEquiv :
    (blockLeviCocycle B κ H c).Extension ≃* leviPreimage B σ := by
  let m := leviCoverMapData B σ κ H c hskew hwithin hcross
  let f := m.toMonoidHom.codRestrict (leviPreimage B σ) (fun x => ⟨x.right, rfl⟩)
  apply MulEquiv.ofBijective f
  constructor
  · intro x y he
    exact m.injective Function.injective_id (B.leviEmbedding_injective F) (congrArg Subtype.val he)
  · intro x
    obtain ⟨g, hg⟩ := x.property
    refine ⟨⟨x.val.left / m.cochain g, g⟩, Subtype.ext (NormalizedTwoCocycle.Extension.ext ?_ hg)⟩
    exact div_mul_cancel _ _

@[simp]
theorem leviCoverEquiv_right (x : (blockLeviCocycle B κ H c).Extension) :
    (leviCoverEquiv B σ κ H c hskew hwithin hcross x).val.right = B.leviEmbedding F x.right := rfl

@[simp]
theorem leviCoverEquiv_inl (a : A) :
    (leviCoverEquiv B σ κ H c hskew hwithin hcross (inl (blockLeviCocycle B κ H c) a)).val = inl σ a :=
  (leviCoverMapData B σ κ H c hskew hwithin hcross).toMonoidHom_inl a

@[simp]
theorem leviCoverEquiv_sectionMap_block (i : Fin B.length) (g : GeneralLinear (B.size i) F) :
    (leviCoverEquiv B σ κ H c hskew hwithin hcross
      (sectionMap (blockLeviCocycle B κ H c) (leviBlockInclusion B i g))).val =
      sectionMap σ (B.leviEmbedding F (leviBlockInclusion B i g)) := by
  apply NormalizedTwoCocycle.Extension.ext
  · change 1 * (leviCoverMapData B σ κ H c hskew hwithin hcross).cochain
      (leviBlockInclusion B i g) = 1
    rw [leviCoverMapData_cochain_block, mul_one]
  · rfl

end Langlands.KazhdanPatterson
