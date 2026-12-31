import Langlands.Endoscopy.Classification.OutsideProduct
import Langlands.Endoscopy.Classification.OutsideMatching

/-! # Fixed-degree specialization of complementary product matching -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local GlobalPacket LocalSystem Tempered Tempered.InducedLabels
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4000000
universe u v w i r o a d b m n k l j t e p q z s₀ c₁ c₂ α β h b₁ m₁ d₁ b₂ h₂ j₂
universe e₀ j₀ z₀ b₀ l₀ l₃ b₃ m₃ d₃ h₃ f₃ j₃ k₃ n₃ z₃ y₃ s₃ t₃ q₃

/-- Complementary test matching before the choice of a common square. The
factorization conditions concern only the functional at the shifted origin. -/
def LocalSystem.ProductSources {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,u,max (u+1) r,o,a} W) (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  ∃ (D : (L.table G.extension).SimpleLifts.{u,v,w,i,u,max (u+1) r,o,0} (G.key ψ))
    (T : D.Places) (U : ∀ v, (T.aux v).table.Transfers.{u,v,w,i,u,max (u+1) r,o,a}),
    (∀ v, (U v).Early.{u,v,w,i,u,r,o,a,u,h,b₁,m₁,d₁} (T.aux v).key) ∧
    ∀ (R : T.Rows.{u,v,w,i,u,max (u+1) r,o,0,h})
      (A : PacketTable.SimpleLifts.Assembly (T.withSigns R)),
      ∃ (M : A.globalization.HeckeSetup.{u,v,w,i,u,max (u+1) r,o,d,b,l,α,β})
        (Q : PairFactors D.blocks) (η : Q.Signs) (S : OutsideSpace M.tensor.away)
        (adm : M.AdmissibleOutside S) (Λ : A.globalization.Cmp → S.tests →ₗ[ℂ] ℂ),
        Late.OddPairs Q ∧
        A.ProductMatching.{u,v,w,i,u,max (u+1) r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β}
          M S adm (L.transfer G.extension) U η Λ ∧
        S.FactoredOrigin.{u,v,w,i,u,max (u+1) r,o,b₂,a,h₂,j₂,l} (Λ 0)

/-- At every index of the stated degree use the local assembly, the
comparisons below the bound and the supplied matching on the global cases. -/
def OutsideSpecializationStatement : Prop :=
  PrincipalReductionStatement.{u,v,w,i,u,max (u+1) r,o,a,u,d₁,h} →
  LatePositiveStatement.{u,v,w,i,u,max (u+1) r,o,0,h} →
  LateAssemblyStatement.{u,v,w,i,u,max (u+1) r,o,a,0} →
  LateHeckeFibreStatement.{α,β,b,d} →
  LateStableValuesStatement.{u,v,w,i,u,max (u+1) r,o,d,b,m,n,j,t,k,e,p,q,z,s₀,c₁,c₂} →
  LateStableEvaluationStatement.{u,v,w,i,u,max (u+1) r,o,d,b,m,n} →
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
          L.ProductSources.{u,v,w,i,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β,h,b₁,m₁,d₁,b₂,h₂,j₂}
            G ψ) →
      ∀ G : Index (Quadratic W), G.degree = N →
        A.AllParameters G ∧ L.row.SquareInput.{u,v,w,i,u,max (u+1) r,o,a,o,u} G ∧
        (L.claims C).UnitaryStage G ∧ ∀ ψ, (L.table G.extension).OccurrenceForms (G.key ψ)

end Langlands.Endoscopy.Classification
