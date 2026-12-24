import Langlands.Endoscopy.Classification.ComponentSystem
import Langlands.Endoscopy.CoTempered.SwapAssembly

/-! # Chart factorization and swapped presentations -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind PacketCoordinates UntwistedGL
universe u t v k i g r o a s z b v₁ v₂

/-- Statements used to construct the geometric part of the scalar reduction. -/
structure ComponentSwapAssemblyLemmas : Prop where
  catalog : ChartCatalogStatement.{u,t,v,k,i,g,max g r,o}
  factor : ChartFactorizationStatement.{t,v,k,i,g,max g r,o,a,b,v₁,v₂,u}
  exchange : FieldExchangeStatement.{u,t,v,k,i,g,max g r,o}
  presentation : SwapPresentationStatement.{u,t,v,k,i,g,max g r,o,s}
  full : FullActionStatement.{t,v,k,i,g,r,o,a,s}
  terminal : TerminalActionStatement.{t,v,k,i,g,r,o,a,s,z}
  equivariance : AubertEquivarianceStatement.{g,max g r,z}

set_option maxHeartbeats 2400000 in
/-- Factorization, normalization and the common swapped presentation used
in `ScalarModels` and `StarLocalModels`, on the given local system. -/
def ComponentSwapAssemblyStatement : Prop :=
  ComponentSwapAssemblyLemmas.{u,t,v,k,i,g,r,o,a,s,z,b,v₁,v₂} →
  EqualExponentStatement.{t,b} → CoTemperedRowsStatement.{t,b} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)), L.PacketInput G → L.ComponentTemperedInput G →
    (∀ ψ, G.CoTempered ψ → (L.transfer G.extension).ECR2 (G.key ψ)) →
    ∀ (U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree),
      U.Assigned → ∀ (A : PacketCoordinates (L.table G.extension))
      {P : StarPlace.{u,t} V} (M : StarFieldModels P (L.table G.extension)),
      StandardRange (L.table G.extension) → SwapAnalysis.{u,t,v,k,i,g,r,o,a,s,z} L G U M →
      ∀ (Y : A.Charts (L.ops G.extension) G),
      ChartAnalysis.{t,v,k,i,g,max g r,o,a,b,v₁,v₂} Y →
      Factors Y ∧
      (∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
        Normalized (L.ops G.extension) p ∧ ResidualScalars (L.ops G.extension) p) ∧
      ∀ (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x),
        ∃ Z : SwapGeometry (L.ops G.extension) U hx.bound hx.2 p,
          p.t = 1 → SwapGeometry.Reflection.{t,v,k,i,g,max g r,o,a,s,z} Z

end Langlands.Endoscopy.CoTempered
