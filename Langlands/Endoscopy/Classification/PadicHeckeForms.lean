import Langlands.Endoscopy.Classification.AuxiliaryDualRows
import Langlands.Endoscopy.Classification.StableHeckeSquares

/-! # Late input and invariant forms from ordinary stabilization at the auxiliary places -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Langlands.Endoscopy.Classification
open GlobalPacket Langlands.Weil.Local Index
universe u v w i g r o a d b m n k l j t e p q z s₀ c₁ c₂ α β h e₀ j₀ z₀ b₀
variable {W : Type u} [Group W] [TopologicalSpace W]

/-- Realizations and tests at one assembly. The auxiliary point relations are
at the keys of the assembly, on the very transfers used for the tests. -/
def PacketTable.SimpleLifts.Assembly.HeckeTests {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}
    (A : PacketTable.SimpleLifts.Assembly T) (E : B.Transfers.{u,v,w,i,g,r,o,a}) : Prop :=
  let Γ := A.globalization
  ∃ (M : Γ.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β}) (R : PairFactors Γ.blocks) (s : R.Signs)
    (U : Γ.AuxTransfers.{u,v,w,i,g,r,o,a}), Late.OddPairs R ∧
    (∀ v, (U v).PointECR1 (Γ.aux v).key ∧ (U v).PointECR2 (Γ.aux v).key) ∧
    A.SquareTests.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M E U s

/-- One choice of lifts, places and dual rows. The realization can use the
assembly supplied by local generation on the sign-defined subsets. -/
def LocalSystem.SquareSources (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W))
    (ψ : G.Param) : Prop :=
  ∃ (D : (L.table G.extension).SimpleLifts.{u,v,w,i,g,r,o,0} (G.key ψ))
    (T : D.Places) (R : T.Rows.{u,v,w,i,g,r,o,0,h}), T.SourceActions R ∧
    ∀ A : PacketTable.SimpleLifts.Assembly (T.withSigns R),
      A.HeckeTests.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} (L.transfer G.extension)

/-- First obtain the earlier comparison on squares, then unitarity for all
parameters at the index. The mixed example needs only its own global data. -/
def PadicHeckeFormsStatement : Prop :=
  LatePositiveStatement.{u,v,w,i,u,max (u+1) r,o,0,h} →
  LateAssemblyStatement.{u,v,w,i,u,max (u+1) r,o,a,0} →
  LateHeckeFibreStatement.{α,β,b,d} →
  LateStableValuesStatement.{u,v,w,i,u,max (u+1) r,o,d,b,m,n,j,t,k,e,p,q,z,s₀,c₁,c₂} →
  LateStableEvaluationStatement.{u,v,w,i,u,max (u+1) r,o,d,b,m,n} →
  ∀ {p₀ : ℕ} [Fact p₀.Prime] (F : PadicField.{u} p₀),
    let W := localWeilGroup F
    ∀ (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} W),
      (∀ (C : Comparisons W) (G : Index (Quadratic W)),
        L.PadicAt.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G →
        (∀ ψ, L.GlobalCase G ψ →
          L.SquareSources.{u,v,w,i,u,max (u+1) r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β,h} G ψ) →
        L.row.SquareInput.{u,v,w,i,u,max (u+1) r,o,a,o,u} G ∧ (L.claims C).UnitaryStage G ∧
          ∀ ψ, (L.table G.extension).OccurrenceForms (G.key ψ)) ∧
      (let H := oddSO 2
       let ψ := mixedPlane W
       let x := H.key ψ
       (L.table none).PairedModels x → L.PointCharacter H ψ →
       L.SquareSources.{u,v,w,i,u,max (u+1) r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β,h} H ψ →
       ¬ H.Tempered ψ ∧ ¬ H.CoTempered ψ ∧ L.GlobalCase H ψ ∧ (L.table none).OccurrenceForms x)

end Langlands.Endoscopy.Classification
