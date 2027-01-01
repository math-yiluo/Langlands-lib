import Langlands.Endoscopy.Classification.OutsideOrdinary

/-! # Fixed standard degree with comparison on pure tensors -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local GlobalPacket LocalSystem Tempered Tempered.InducedLabels
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 6400000
universe u v w i r o a h d b χ δ z₁ m n k j t e p q z c₁ c₂ α₀ β₀ b₂ h₂ j₂ b₁ m₁ d₁
universe e₀ j₀ z₀ b₀ l₀ l₃ b₃ m₃ d₃ h₃ f₃ j₃ k₃ n₃ z₃ y₃ s₃ t₃ q₃

/-- A globalization with early auxiliary transfers. For each signed
assembly the ordinary chart realizes the comparison on pure tensors. -/
def LocalSystem.OrdinarySources {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} W) (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  ∃ (D : (L.table G.extension).SimpleLifts.{u,v,w,i,u,max (u+1) r,o,0} (G.key ψ))
    (T : D.Places) (P : PacketTable.SimpleLifts.FiniteData T)
    (U : ∀ v, (T.aux v).table.Transfers.{u,v,w,i,u,max (u+1) r,o,a}),
    (∀ v, (U v).Early.{u,v,w,i,u,r,o,a,u,h,b₁,m₁,d₁} (T.aux v).key) ∧
    ∀ (R : T.Rows.{u,v,w,i,u,max (u+1) r,o,0,h})
      (A : PacketTable.SimpleLifts.Assembly (T.withSigns R)),
      ∃ (O : Late.OrdinaryOrigin.{d,b,χ,δ,z₁} P.base.F D.E (G.key ψ).G.degree)
        (C : P.Chart R A O) (J : PairFactors D.blocks) (sgn : J.Signs),
        Late.OddPairs J ∧
        C.PureComparison.{u,v,w,i,u,max (u+1) r,o,a,h,d,b,χ,δ,z₁,m,n,k,j,t,e,p,q,z,c₁,c₂,
          α₀,β₀,b₂,h₂,j₂} sgn (L.transfer G.extension) U

/-- The earlier induction goes only through smaller degrees. At the given
degree the ordinary comparison is invoked after all local relations. -/
def OutsideDegreeStatement : Prop :=
  PrincipalReductionStatement.{u,v,w,i,u,max (u+1) r,o,a,u,d₁,h} →
  LatePositiveStatement.{u,v,w,i,u,max (u+1) r,o,0,h} →
  LateAssemblyStatement.{u,v,w,i,u,max (u+1) r,o,a,0} →
  LateHeckeFibreStatement.{0,0,0,d} →
  LateStableValuesStatement.{u,v,w,i,u,max (u+1) r,o,d,0,m,n,j,t,k,e,p,q,z,0,c₁,c₂} →
  LateStableEvaluationStatement.{u,v,w,i,u,max (u+1) r,o,d,0,m,n} →
  LateCutComparisonStatement.{u,v,w,i,u,max (u+1) r,o,d,0,m,n,k,0,j,t,e,p,q,z,c₁,c₂,0,0,α₀,β₀} →
  ∀ {p₀ : ℕ} [Fact p₀.Prime] (F : PadicField.{u} p₀),
    let W := localWeilGroup F
    ∀ (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} W) (C : Comparisons W) (N : ℕ)
      (row : TablePlace.{u,v,w,i,u,max (u+1) r,o,a} → Prop → Prop),
      PadicCoPrinciples.{u,v,w,i,r,o,a,l₃,d₃,y₃,s₃,t₃,q₃} row →
      L.PadicRowsThrough.{u,v,w,i,r,o,a,l₃,b₃,m₃,d₃,h₃,f₃,j₃,k₃,n₃,z₃,y₃,s₃,t₃,q₃,e₀,j₀,z₀,b₀,l₀}
        F C row N →
      L.PadicPrior.{u,v,w,i,r,o,a,e₀,j₀,z₀,b₀} F C N →
      let D := L.row.lateComparisons.{u,v,w,i,u,max (u+1) r,o,a,e₀,j₀,z₀,b₀} C
      let A := L.row.componentClaims D
      (∀ G : Index (Quadratic W), G.degree = N → A.Below G → C.restricted G → A.AllParameters G →
        ∀ ψ, L.GlobalCase G ψ →
          L.OrdinarySources.{u,v,w,i,r,o,a,h,d,b,χ,δ,z₁,m,n,k,j,t,e,p,q,z,c₁,c₂,α₀,β₀,b₂,h₂,j₂,
            b₁,m₁,d₁} G ψ) →
      ∀ G : Index (Quadratic W), G.degree = N →
        A.AllParameters G ∧ L.row.SquareInput.{u,v,w,i,u,max (u+1) r,o,a,o,u} G ∧
        (L.claims C).UnitaryStage G ∧ ∀ ψ, (L.table G.extension).OccurrenceForms (G.key ψ)

end Langlands.Endoscopy.Classification
