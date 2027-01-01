import Langlands.Endoscopy.Classification.OutsideSetup
import Langlands.Endoscopy.Classification.OutsidePlaces
import Langlands.Endoscopy.Classification.OutsideRemainder
import Langlands.Endoscopy.Classification.OutsideCuts

/-! # Ordinary comparison after the two arithmetic splittings -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 6400000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
namespace Langlands.Endoscopy.Classification
open GlobalPacket PacketTable PacketTable.SimpleLifts
universe u v w i g r o a h d b χ δ z₁ m n k j t e p q z c₁ c₂ α₀ β₀ b₂ h₂ j₂

namespace PacketTable.SimpleLifts.FiniteData.Chart
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}
    {P : FiniteData T} {R : T.Rows.{u,v,w,i,g,r,o,0,h}} {A : Assembly (T.withSigns R)}
    {O : Late.OrdinaryOrigin.{d,b,χ,δ,z₁} P.base.F D.E x.G.degree} (C : P.Chart R A O)
    {J : PairFactors A.globalization.blocks} (sgn : J.Signs)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a})

/-- The local data at the additional places and the remaining tests for
comparison with the ordinary model. The additional places contain the bad
places away from the distinguished and auxiliary ones. -/
def PureComparison : Prop :=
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
          A.CutGenerators.{u,v,w,i,g,r,o,a,d,0,m,n,k,0,j,t,e,p,q,z,c₁,c₂,0,0,α₀,β₀,h₂,j₂}
            M S adm sgn C' E U p₀ H.A T₀ L

end PacketTable.SimpleLifts.FiniteData.Chart

/-- Produce the outside vector from arithmetic charts and pure comparison
without making a choice of expansion or positive test in the inputs. -/
def OutsideOrdinaryStatement : Prop :=
  LateHeckeFibreStatement.{0,0,0,d} →
  LateStableValuesStatement.{u,v,w,i,g,r,o,d,0,m,n,j,t,k,e,p,q,z,0,c₁,c₂} →
  LateStableEvaluationStatement.{u,v,w,i,g,r,o,d,0,m,n} →
  LateCutComparisonStatement.{u,v,w,i,g,r,o,d,0,m,n,k,0,j,t,e,p,q,z,c₁,c₂,0,0,α₀,β₀} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}
    (P : FiniteData T) (R : T.Rows.{u,v,w,i,g,r,o,0,h}) (A : Assembly (T.withSigns R))
    (O : Late.OrdinaryOrigin.{d,b,χ,δ,z₁} P.base.F D.E x.G.degree) (C : P.Chart R A O)
    {J : PairFactors A.globalization.blocks} (sgn : J.Signs)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a}),
    Late.OddPairs J → C.PureComparison.{u,v,w,i,g,r,o,a,h,d,b,χ,δ,z₁,m,n,k,j,t,e,p,q,z,c₁,c₂,α₀,β₀,b₂,h₂,j₂}
      sgn E U → ∃ Y : A.globalization.Cmp → ℂ, Y 0 ≠ 0 ∧ A.globalization.OutsideSquares E U sgn Y

end Langlands.Endoscopy.Classification
