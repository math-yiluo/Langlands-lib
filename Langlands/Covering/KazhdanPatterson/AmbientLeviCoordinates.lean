import Langlands.Covering.KazhdanPatterson.CrossBlockCommutator
import Langlands.Covering.KazhdanPatterson.LeviCoverComparison

/-! # Block coordinates on the ambient Levi cover -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl sectionMap)

attribute [local instance] trivialCoefficientAction

variable {r : ℕ} {F A : Type*} [Field F] [CommGroup A]
  (B : BlockShape r) (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ)

/-- Restrict the ambient cocycle to a block and remove its determinant twist. -/
def ambientUntwistedBlockCocycle (i : Fin B.length) :
    CentralTwoCocycle (GeneralLinear (B.size i) F) A :=
  (σ.pullback (ambientBlock B i)).pointwiseMul (determinantTwist H (-c))

private theorem ambientUntwistedBlockCocycle_retwist
    (i : Fin B.length) (g h : GeneralLinear (B.size i) F) :
    σ (ambientBlock B i g, ambientBlock B i h) =
      (ambientUntwistedBlockCocycle B σ H c i).pointwiseMul (determinantTwist H c) (g, h) := by
  simp only [ambientUntwistedBlockCocycle, CentralTwoCocycle.pointwiseMul_apply,
    CentralTwoCocycle.pullback_apply, determinantTwist_apply, zpow_neg, mul_assoc, inv_mul_cancel,
    mul_one]

/-- The block formula using the restrictions of the ambient extension inside the blocks. -/
def ambientLeviCocycle : CentralTwoCocycle (B.Levi F) A :=
  blockLeviCocycle B (ambientUntwistedBlockCocycle B σ H c) H c

variable
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
  (hskew : ∀ a b, H b a = (H a b)⁻¹) (e : ℕ) (he : (e : F) ≠ 0)
  (hA : ∀ a : A, a ^ e = 1)

/-- The cochain comparing the ambient Levi restriction and its block coordinates. -/
def ambientLeviMapData : NormalizedTwoCocycle.MapData (ambientLeviCocycle B σ H c)
    σ (MonoidHom.id A) (B.leviEmbedding F) :=
  leviCoverMapData B σ (ambientUntwistedBlockCocycle B σ H c) H c hskew
    (ambientUntwistedBlockCocycle_retwist B σ H c)
    (fun _ _ hij => ambientCrossBlockRatio B σ H c hσ hskew e he hA hij)

/-- The block coordinates give the full preimage of the standard Levi in the ambient cover. -/
noncomputable def ambientLeviCoverEquiv :
    (ambientLeviCocycle B σ H c).Extension ≃* leviPreimage B σ :=
  leviCoverEquiv B σ (ambientUntwistedBlockCocycle B σ H c) H c hskew
    (ambientUntwistedBlockCocycle_retwist B σ H c)
    (fun _ _ hij => ambientCrossBlockRatio B σ H c hσ hskew e he hA hij)

@[simp]
theorem ambientLeviCoverEquiv_right (x : (ambientLeviCocycle B σ H c).Extension) :
    (ambientLeviCoverEquiv B σ H c hσ hskew e he hA x).val.right = B.leviEmbedding F x.right := rfl

@[simp]
theorem ambientLeviCoverEquiv_inl (a : A) :
    (ambientLeviCoverEquiv B σ H c hσ hskew e he hA (inl (ambientLeviCocycle B σ H c) a)).val =
      inl σ a :=
  (ambientLeviMapData B σ H c hσ hskew e he hA).toMonoidHom_inl a

@[simp]
theorem ambientLeviCoverEquiv_sectionMap_block
    (i : Fin B.length) (g : GeneralLinear (B.size i) F) :
    (ambientLeviCoverEquiv B σ H c hσ hskew e he hA
      (sectionMap (ambientLeviCocycle B σ H c) (leviBlockInclusion B i g))).val =
      sectionMap σ (ambientBlock B i g) :=
  leviCoverEquiv_sectionMap_block B σ (ambientUntwistedBlockCocycle B σ H c) H c hskew
    (ambientUntwistedBlockCocycle_retwist B σ H c)
    (fun _ _ hij => ambientCrossBlockRatio B σ H c hσ hskew e he hA hij) i g

end Langlands.KazhdanPatterson
