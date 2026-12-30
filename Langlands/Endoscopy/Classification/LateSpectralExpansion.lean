import Langlands.Endoscopy.Classification.LatePositiveFactor
import Langlands.Endoscopy.Classification.LateProductSeries
import Langlands.Endoscopy.Classification.LateTransferValues

/-! # The spectral series of the ordinary discrete Hecke fibre -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
namespace Langlands.Endoscopy.Classification
universe u v w i g r o a k l
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.Globalization.FixedStage
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {Γ : B.Globalization.{u,v,w,i,g,r,o,0} x}
    (S : Γ.FixedStage.{u,v,w,i,g,r,o,a,k,l} D)

/-- Additional geometric conditions on the coordinates and the local
character formula at the distinguished place for every component. -/
structure PlaceData : Prop where
  outside : ∀ v y, (S.tensor.coordinates (ofPlace S.F S.stage.G (.inr (S.place v)) y)).2 = 1
  components : ∀ v, Nonempty (Γ.jointGroup v).ComponentChoice
  distinguished : ∀ y, ∃ d : ℂ, ∀ f, S.factors.distinguished y f =
    d * B.componentTrace x (Γ.atPlace.localization.full y.val) f

abbrev Selected := ↥(S.discrete.parts S.q S.radius S.classValue)

/-- Local occurrences for the actual copies of the selected isotypic classes. -/
abbrev Occurrences := ∀ (j : S.Selected) v,
  (Γ.jointGroup v).CopyFactor.{g,r} S.discrete j.val (S.place v) (S.localPoints v).symm

/-- The term for a class counts the multiplicity of one copy exactly once. -/
def productTerms (C : ∀ v, (Γ.jointGroup v).ComponentChoice) (T : S.Occurrences)
    (b : S.Selected → ℝ) (hb : ∀ j, 0 ≤ b j) : Γ.ProductTerms.{u,v,w,i,g,r,o,g,0} where
  I := S.Selected
  term v j := (T j v).discrete (C v)
  weight j := (S.discrete.mult j.val : ℝ) * b j
  nonneg j := mul_nonneg (Nat.cast_nonneg _) (hb j)

def Expansion : Prop :=
  ∃ (C : ∀ v, (Γ.jointGroup v).ComponentChoice) (T : S.Occurrences)
    (b : S.Selected → ℝ) (hb : ∀ j, 0 ≤ b j),
    (∀ (j : S.Selected) (t : ∀ v, (Γ.jointGroup v).IdentityTest),
      S.discrete.character j.val (S.tensor.test fun v => (C v).average (t v)) =
        (b j : ℂ) * ∏ v, (Γ.jointGroup v).theta ((T j v).discrete (C v)).label (t v).val) ∧
    (S.productTerms C T b hb).SumsTo S.jointValue

end PacketTable.Globalization.FixedStage

/-- Fixed-field packet identities with the specified component characters and
the ordinary trace on the whole Hecke class. -/
def LocalSystem.PlacePrior (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, L.GlobalCase G ψ →
    ∃ (Γ : (L.table G.extension).Globalization.{u,v,w,i,g,r,o,0} (G.key ψ))
      (S : Γ.FixedStage.{u,v,w,i,g,r,o,a,k,l} (L.transfer G.extension)), S.PlaceData

/-- The series is obtained on the unaveraged joint tests. Thus the earlier
input needs no separate assumption of a discrete product expansion. -/
def LateSpectralExpansionStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x) (S : Γ.FixedStage.{u,v,w,i,g,r,o,a,k,l} D),
    S.PlaceData → S.Expansion) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)), (∀ ψ, L.GlobalCase G ψ → (L.transfer G.extension).ECR2 (G.key ψ)) →
    L.PlacePrior.{u,v,w,i,g,r,o,a,k,l} G → L.EarlierInput.{u,v,w,i,g,r,o,a,0,g,g,g} G

end Langlands.Endoscopy.Classification
