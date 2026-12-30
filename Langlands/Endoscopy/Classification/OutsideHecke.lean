import Langlands.Endoscopy.Classification.OutsideSquares
import Langlands.Endoscopy.Classification.PadicAuxiliarySources

/-! # Fixed outside tests and the early auxiliary sources in the p-adic induction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local GlobalPacket LocalSystem
open scoped Classical
universe u v w i g r o a d b m n k l j t e p q z s₀ c₁ c₂ α β h b₁ m₁ d₁ e₀ j₀ z₀ b₀
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.SimpleLifts.Assembly
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places} (A : SimpleLifts.Assembly T)

/-- Stable matching on products of squares, with the remaining local factors
indexed by the shifted component. Only the common scale may vary with the tuple. -/
def OutsideTests (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a})
    {R : PairFactors A.globalization.blocks} (η : R.Signs) (O : A.globalization.Cmp → ℂ) : Prop :=
  let Γ := A.globalization
  ∀ C U' C', M.system.Expansions M.I M.levels M.stable C U' C' →
    ∀ f, (B.group x).IsIdentitySquare f → ∀ t₀ : Γ.Tests,
    (∀ v, (Γ.pointGroup v).IsIdentitySquare (t₀ v)) →
    ∃ (c : ℝ) (T : Γ.Cmp → ℂ), 0 < c ∧ Γ.TransferProduct E U c f t₀ T ∧
      A.StableTest.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M η C'
        (M.tensor.test (Γ.jointTest f t₀)) (Γ.withOutside O T)

end PacketTable.SimpleLifts.Assembly

/-- The input at a globalization key. The same early auxiliary transfers
are used for the endoscopic evaluations and for the local constructions. -/
def LocalSystem.OutsideSources (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} W)
    (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  ∃ (D : (L.table G.extension).SimpleLifts.{u,v,w,i,u,max (u+1) r,o,0} (G.key ψ))
    (T : D.Places) (U : ∀ v, (T.aux v).table.Transfers.{u,v,w,i,u,max (u+1) r,o,a}),
    (∀ v, (U v).Early.{u,v,w,i,u,r,o,a,u,h,b₁,m₁,d₁} (T.aux v).key) ∧
    ∀ (R : T.Rows.{u,v,w,i,u,max (u+1) r,o,0,h})
      (A : PacketTable.SimpleLifts.Assembly (T.withSigns R)),
      ∃ (M : A.globalization.HeckeSetup.{u,v,w,i,u,max (u+1) r,o,d,b,l,α,β})
        (Q : PairFactors D.blocks) (η : Q.Signs) (O : A.globalization.Cmp → ℂ),
        Late.OddPairs Q ∧ O 0 ≠ 0 ∧
        A.OutsideTests.{u,v,w,i,u,max (u+1) r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β}
          M (L.transfer G.extension) U η O

/-- Apply the ordinary comparison to the weighted terms. With the previous
local stages this yields forms on all the original packet occurrences. -/
def OutsideHeckeStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places} (A : PacketTable.SimpleLifts.Assembly T)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    {R : PairFactors A.globalization.blocks} (η : R.Signs),
    A.OrdinaryAverage.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M η →
    ∀ (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a})
      (O : A.globalization.Cmp → ℂ),
    A.OutsideTests.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M E U η O →
    A.globalization.OutsideSquares E U η O) ∧
  (PrincipalReductionStatement.{u,v,w,i,u,max (u+1) r,o,a,u,d₁,h} →
   OrderedAubertStatement.{u,v,w,i,u,max (u+1) r,o,a,h} →
   LatePositiveStatement.{u,v,w,i,u,max (u+1) r,o,0,h} →
   LateAssemblyStatement.{u,v,w,i,u,max (u+1) r,o,a,0} →
   LateHeckeFibreStatement.{α,β,b,d} →
   LateStableValuesStatement.{u,v,w,i,u,max (u+1) r,o,d,b,m,n,j,t,k,e,p,q,z,s₀,c₁,c₂} →
   LateStableEvaluationStatement.{u,v,w,i,u,max (u+1) r,o,d,b,m,n} →
   ∀ {p₀ : ℕ} [Fact p₀.Prime] (F : PadicField.{u} p₀),
     let W := localWeilGroup F
     ∀ (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} W) (C : Comparisons W) (G : Index (Quadratic W)),
       L.PadicAt.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C G →
       (∀ ψ, L.GlobalCase G ψ →
         L.OutsideSources.{u,v,w,i,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β,h,b₁,m₁,d₁} G ψ) →
       L.row.SquareInput.{u,v,w,i,u,max (u+1) r,o,a,o,u} G ∧ (L.claims C).UnitaryStage G ∧
         ∀ ψ, (L.table G.extension).OccurrenceForms (G.key ψ))

end Langlands.Endoscopy.Classification
