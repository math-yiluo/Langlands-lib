import Langlands.Endoscopy.GlobalPacket.Exhaustion.StableFactors
import Langlands.Stabilization.Global.HeckeBlockProjection

/-! # Arithmetic support from the total stable product identity -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5800
set_option maxHeartbeats 4900000
open scoped CategoryTheory.MonObj Classical NumberField
open Filter Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open HeckeBlockComposite HeckeBlockProjection HeckeBlockRadius HeckeBlockTransfer HeckeBlockMatrices
universe u

/-- Require block and arithmetic data only for tensors visible on one
of the symmetric tests spanning the domain of the total identity. -/
def ProjectedProducts {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E} {C : CuspidalData.{u}} {T : Target F N E c}
    (S : Source T C) {Z X Y : HeckeStage F} (P : HeckeParameter Z E C N)
    (R : HeckeRanks F E C) (t : ℝ) (σ : HeckeData.Symmetries F Y.G)
    (A : HeckeTransfer Y.U Y.D X.U X.D) (D : HeckeTransfer X.U X.D Z.U Z.D)
    (L : Y.D.space →ₗ[ℂ] ℂ) (U : Y.U.LevelParts Y.D) : Prop :=
  ∃ (H : Rows R N Y σ) (B : Set (Y.D.symmetric σ)),
    Total H L ∧ Displays H (D.transfer.val ∘ A.transfer.val) U B ∧
    ∀ d i, (∃ f ∈ B, H.value f d i ≠ 0) →
      let K := H.L d i
      let M := H.M d i
      K.n + M.n = N ∧ Compatible P K ∧ Compatible P M ∧ t ^ 2 = K.t ^ 2 + M.t ^ 2 ∧
      (∃ (a : Family Y d) (b : Twist P K) (e : Twist P M), Chain P A D a.a b e) ∧
      ∃ (V : Target F K.n E c) (W : Target F M.n E c),
        T.ProductTests V W ∧ LowerStable S K V ∧ LowerStable S M W

/-- Project to each composite transfer fibre and keep just the contributing
pairs with their own lower arithmetic data. -/
def ProjectedProductsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E} {C : CuspidalData.{u}} {T : Target F N E c}
    (S : Source T C) {Z X Y : HeckeStage F} (P : HeckeParameter Z E C N)
    (R : HeckeRanks F E C) (t : ℝ) (σ : HeckeData.Symmetries F Y.G)
    (A : HeckeTransfer Y.U Y.D X.U X.D) (D : HeckeTransfer X.U X.D Z.U Z.D)
    (L : Y.D.space →ₗ[ℂ] ℂ) (U : Y.U.LevelParts Y.D) (W : Y.U.ClassParts Y.D),
    (∀ᶠ v in cofinite, ∀ hv : v ∉ Z.U.bad, Nonempty (HeckeDualBlocks.Chart P hv)) →
    Opposite P → 0 ≤ t → Y.StableExpansion L U W →
    ProjectedProducts S P R t (Y := Y) (X := X) σ A D L U →
    StableFactors S P R t (Y := Y) σ (D.transfer.val ∘ A.transfer.val) W

end Langlands.Endoscopy.GlobalPacket.Exhaustion
