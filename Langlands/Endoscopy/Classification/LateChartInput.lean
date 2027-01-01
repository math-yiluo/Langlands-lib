import Langlands.Endoscopy.Classification.LateCutInput
import Langlands.Endoscopy.Classification.OutsideOrdinary
import Langlands.Endoscopy.Classification.AuxiliaryLocalRows
import Langlands.Endoscopy.Classification.AuxiliaryDualRows

/-! # Ordinary arithmetic charts for the restricted discrete comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 8000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Analysis.OperatorIdeals
namespace Langlands.Endoscopy.Classification
open GlobalPacket PacketTable PacketTable.SimpleLifts
universe u v w i g r o a h d b χ δ z₁ m n k j t e p q z c₁ c₂ α₀ β₀ b₂ h₂ j₂ τ b₁ m₁ d₁

namespace PacketTable.SimpleLifts
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}

/-- Match pure tests with a remaining square. The vector may depend on
the pure test, but it works for every tuple at the variable places. -/
def Assembly.AllGenerators (A : Assembly T)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,0,0,0,0})
    (S : OutsideSpace M.tensor.away) (adm : M.AdmissibleOutside S)
    {J : PairFactors A.globalization.blocks} (sgn : J.Signs) (C' : ℝ → M.system.Classes)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a})
    {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {ν : Measure Z} {I : Type} [Fintype I]
    (p₀ : I → OutsidePlace.{g}) (H : OutsideCoordinates (fun i => (p₀ i).group) M.tensor.away ν)
    (T₀ : OutsideSpace ν) (L : T₀.TraceData.{h₂,j₂}) : Prop :=
  let Γ := A.globalization
  ∃ Y : (B.group x).IdentityTest → Γ.Tests → Γ.Cmp → ℂ,
    (∀ f t₀, Γ.TransferProduct E U 1 f t₀ (Y f t₀)) ∧
    ∀ (a₀ : ∀ i, (p₀ i).group.IdentityTest) (b₀ : T₀.roots) (s : S.tests),
      s.val = H.tensor a₀ (T₀.cross b₀ b₀).val → ∃ w₀ : Γ.Cmp → ℂ,
        (∀ f t₀, (M.outsideTest S adm s (Γ.jointTest f t₀), Γ.withOutside w₀ (Y f t₀)) ∈
          A.cutSpan.{u,v,w,i,g,r,o,d,0,m,n,k,0,j,t,e,p,q,z,c₁,c₂,0,0,α₀,β₀} M sgn C') ∧
        w₀ 0 = (∏ i, (p₀ i).value (a₀ i)) *
          (L.d * ∑ i, operatorTrace ((L.R i).act ν (T₀.cross b₀ b₀).val))

namespace FiniteData.Chart
variable {P : FiniteData T} {R : T.Rows.{u,v,w,i,g,r,o,0,h}} {A : Assembly (T.withSigns R)}
    {O : Late.OrdinaryOrigin.{d,b,χ,δ,z₁} P.base.F D.E x.G.degree} (C : P.Chart R A O)
    {J : PairFactors A.globalization.blocks} (sgn : J.Signs)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a})

/-- The two arithmetic splittings of `PureComparison`, with normalized
variable transfer products and unrestricted variable tests. -/
def AllProducts : Prop :=
  ∃ S₀ : Finset (FinitePlace P.base.F), ∀ (Q : C.Split) (V : Finset (FinitePlace P.base.F)),
    (∀ v ∈ V, v ≠ P.base.u₀ ∧ v ∉ Set.range P.base.v) →
    (∀ v, v ≠ P.base.u₀ → v ∉ Set.range P.base.v → v ∉ V → v ∉ S₀ ∧ P.GoodAbove v) →
    let l := P.base.selected Q.hi
    let w₀ := P.base.additional V
    ∃ (p₀ : V → OutsidePlace.{g}) (_ : ∀ i, SecondCountableTopology (p₀ i).group.X)
      (e₀ : ∀ i, PlaceGroupPoints P.base.F O.X.G (w₀ i) ≃ₜ* (p₀ i).group.identity.toSubgroup),
      (∀ i₀, (p₀ i₀).Source.{u,v,w,i,g,r,o,b₂,a}) ∧
      ∀ H : RemainingCoordinates O.X w₀ l (fun i => (p₀ i).group) e₀ Q.away,
      letI : SecondCountableTopology (RemainingGroup O.X w₀ l) :=
        TopologicalSpace.secondCountableTopology_induced _ (AdelicGroupPoints P.base.F O.X.G)
          (fun y : RemainingGroup O.X w₀ l => y.val)
      letI : BorelSpace (RemainingGroup O.X w₀ l) :=
        Subtype.borelSpace (fun y : AdelicGroupPoints P.base.F O.X.G => y ∈ RemainingGroup O.X w₀ l)
      ∃ (T₀ : OutsideSpace H.ν) (L : T₀.TraceData.{h₂,j₂}),
        RemainingTests O.X (fun x => (H.A.coord (dropFiniteFactors P.base.F O.X.G l x)).2) T₀ ∧
        ∀ S : OutsideSpace Q.away, S.roots = H.A.rootSpan T₀ → S.tests = H.A.testSpan T₀ →
        ∀ hs : ∀ s : S.tests, ComplementaryTest O.X l s.val,
        let M := Q.setup S hs 0
        ∀ (adm : M.AdmissibleOutside S) C₀ U' C', M.system.Expansions M.I M.levels M.stable C₀ U' C' →
          A.AllGenerators.{u,v,w,i,g,r,o,a,d,m,n,k,j,t,e,p,q,z,c₁,c₂,α₀,β₀,h₂,j₂}
            M S adm sgn C' E U p₀ H.A T₀ L

end FiniteData.Chart
end PacketTable.SimpleLifts

/-- The ordinary model and normalized pure comparisons are needed only for
assemblies built from the auxiliary rows. -/
def LocalSystem.ChartSources {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,max g (τ+1) r,o,a} W) (G : Index (Quadratic W)) (ψ : G.Param) : Prop :=
  let B := L.table G.extension
  let E := L.transfer G.extension
  let x := G.key ψ
  E.OrbitalMatch x (B.P x).sArthur ∧
  ∃ (D : B.SimpleLifts.{u,v,w,i,g,max g (τ+1) r,o,0} x) (T : D.Places)
    (P : FiniteData T) (U : ∀ v, (T.aux v).table.Transfers.{u,v,w,i,g,max g (τ+1) r,o,a}),
    (∀ v, (U v).Early.{u,v,w,i,g,r,o,a,τ,h,b₁,m₁,d₁} (T.aux v).key) ∧
    ∀ (R : T.Rows.{u,v,w,i,g,max g (τ+1) r,o,0,h}) (A : Assembly (T.withSigns R)),
      (∀ v, Nonempty (A.globalization.jointGroup v).ComponentChoice) ∧
      ∃ (O : Late.OrdinaryOrigin.{d,b,χ,δ,z₁} P.base.F D.E x.G.degree) (C : P.Chart R A O)
        (J : PairFactors D.blocks) (sgn : J.Signs), Late.OddPairs J ∧
        C.AllProducts.{u,v,w,i,g,max g (τ+1) r,o,a,h,d,b,χ,δ,z₁,m,n,k,j,t,e,p,q,z,c₁,c₂,α₀,β₀,b₂,h₂,j₂}
          sgn E U

/-- The all-tests comparison also specializes to the square version.
With the earlier local inputs it yields the discrete fibre at each required key. -/
def LateChartInputStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}
    (P : FiniteData T) (R : T.Rows.{u,v,w,i,g,r,o,0,h}) (A : Assembly (T.withSigns R))
    (O : Late.OrdinaryOrigin.{d,b,χ,δ,z₁} P.base.F D.E x.G.degree) (C : P.Chart R A O)
    {J : PairFactors A.globalization.blocks} (sgn : J.Signs)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a}),
    C.AllProducts.{u,v,w,i,g,r,o,a,h,d,b,χ,δ,z₁,m,n,k,j,t,e,p,q,z,c₁,c₂,α₀,β₀,b₂,h₂,j₂} sgn E U →
    C.PureComparison.{u,v,w,i,g,r,o,a,h,d,b,χ,δ,z₁,m,n,k,j,t,e,p,q,z,c₁,c₂,α₀,β₀,b₂,h₂,j₂} sgn E U) ∧
  (LocalSystem.PrincipalReductionStatement.{u,v,w,i,g,max g (τ+1) r,o,a,τ,d₁,h} →
    OrderedAubertStatement.{u,v,w,i,g,max g (τ+1) r,o,a,h} →
    LatePositiveStatement.{u,v,w,i,g,max g (τ+1) r,o,0,h} →
    LateAssemblyStatement.{u,v,w,i,g,max g (τ+1) r,o,a,0} →
    ∀ {W : Type u} [Group W] [TopologicalSpace W]
      (L : LocalSystem.{u,v,w,i,g,max g (τ+1) r,o,a} W) (G : Index (Quadratic W)),
      (L.table G.extension).TrivialEndpoint →
      (∀ ψ, L.GlobalCase G ψ → L.PointCharacter G ψ ∧
        L.ChartSources.{u,v,w,i,g,r,o,a,h,d,b,χ,δ,z₁,m,n,k,j,t,e,p,q,z,c₁,c₂,α₀,β₀,b₂,h₂,j₂,τ,b₁,m₁,d₁}
          G ψ) →
      L.CutPrior.{u,v,w,i,g,max g (τ+1) r,o,a,d,0,m,n,k,0,j,t,e,p,q,z,c₁,c₂,0,0,α₀,β₀} G ∧
      L.row.EarlierInput.{u,v,w,i,g,max g (τ+1) r,o,a,0,g,g,g} G)

end Langlands.Endoscopy.Classification
