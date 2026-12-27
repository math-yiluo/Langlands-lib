import Langlands.Endoscopy.CoTempered.InitialNegative
import Langlands.Endoscopy.CoTempered.InitialChosen

/-! # Using the same induction tower on the reflected table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter GeneralLinear ECR Packet Finsupp
open AubertLevi InitialAction InitialLanglands
open scoped Classical
universe t v k i g r o w u l h j p
set_option maxHeartbeats 3600000

namespace InitialLift
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {W : Type w} [DecidableEq W]
    {Λ : Type l} (S : StandardModules.{g,max g r,l} Λ) (f : Λ → W)
    {E : Type u} [Field E] [TopologicalSpace E] {J : TableJacquetData B E W}
    (T : JacquetTable B W) (U : Equiv.Perm (TableIrr B)) (Q : InitialTower.System J)
    (use isolated : W → Prop)

/-- Cut, movement and ordered induction data, all on the original tower. -/
structure Inputs : Prop where
  subset : ∀ b, isolated b → use b
  induction : ∀ b, use b → J.ActualInduction b 1 (Q.A b)
  line : ∀ b, use b → InitialCut.Line.{w,t,v,k,i,g,r,o,h,j,p} T b (InitialTower.data Q b)
  movement : ∀ b, isolated b →
    InitialMovement T.system T.spectrum.code U.symm b (InitialReconstruction.kept Q b)
  words : let N := fun b d => transport U (T.jac b d)
    ∀ (σ τ : TableOcc B) b m y, InitialReduced T.system σ → InitialReduced T.system τ →
      (b,1) ∈ T.system.param σ → (T.system.param τ).count (b,1) ≤ 1 → 0 < m + y →
      (N b 1 ^ (m+1)) (single (U.symm σ.code) 1) = 0 →
      ascentJacquet N b m y (single (U.symm σ.code) 1) (U.symm τ.code) ≠ 0 →
      J.Reaches b (U.symm σ.code).1 (m+y) (U.symm τ.code).1 →
      Nonempty (InitialReconstruction.Word S f N Q (U.symm σ.code) (U.symm τ.code) b m y)
end InitialLift

/-- Choose the negative table and lift the original induction tower to it.
Only the comparison of adjacent moves and leading blocks uses the new segment models. -/
def InitialLiftStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K} {W : Type w} [DecidableEq W]
    {Λ : Type l} (S : StandardModules.{g,max (g+1) r,l} Λ) (f : Λ → W)
    {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} (Y : F.TopologicalData),
    letI := Y.topology
    ∀ (c : F.Carrier ≃+* F.Carrier) (hc : Continuous c) (hc' : Continuous c.symm)
      (J : TableJacquetData B F.Carrier W) (T : JacquetTable B W) (δ : B.Duality)
      (U : Equiv.Perm (TableIrr B)) (use isolated : W → Prop)
      (att : W → ∀ n, SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear n F.Carrier) → Prop),
      let φ := fun b => dualAction (J.rank b) c hc hc'
      let N := fun b d => transport U (T.jac b d)
      JacquetHead.Action δ U → J.AttachedRank att → J.SegAttached Y.toLocalFieldData att →
      J.Actual T.jac → Entries J φ δ →
      (∀ b, use b → ∀ A, att b (J.rank b) A →
        Nonempty ((SmoothRep.pullback (φ b) A).representation.Equiv A.representation)) →
      ∀ (x : TableIrr B) (dim : W → ℕ) (ξ : Multiset (W × ℕ))
        (C : ClassicalParabolics F.Carrier (B.Y.group x.1).X),
        J.LeviMatch x.1 C → (∀ b d, 2 ≤ d → (b,d) ∈ ξ → J.rank b = dim b) →
        ∀ Q : InitialTower.System.{t,v,k,i,g,max (g+1) r,o,w,u} J,
          InitialLift.Inputs.{t,v,k,i,g,max (g+1) r,o,w,u,l,h,j,p} S f T U Q use isolated →
          ∃ Z : NegativeModels Y x N dim ξ, Z.C = C ∧
            ∃ R : InitialTower.System.{t,v,k,i,g,max (g+1) r,o,w,u} Z.N,
              R.A = Q.A ∧ R.cap = Q.cap ∧ R.useAt = Q.useAt ∧
              (∀ b, use b → HEq (J.seg b 1) (Z.N.seg b 1)) ∧
              (InitialMoves.Inputs.{g,max (g+1) r,i,o,w,t,v,k,l,u} S f Z.N →
                InitialChosen.Routes.{u,g,max (g+1) r,i,o,w,t,v,k,l,h,j,p}
                  S T U f N R use isolated)

end Langlands.Endoscopy.CoTempered
