import Langlands.Endoscopy.Classification.LateSpectralExpansion
import Langlands.Endoscopy.Classification.StableHeckeSquares

/-! # Earlier input from stable tests and local transfer on the fixed field -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexOrder
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeSpectrum
namespace Langlands.Endoscopy.Classification
open GlobalPacket
universe u v w i g r o a d b m n k l j t e p q z s₀ c₁ c₂ α β
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

/-- Span at the Arthur element, tested on all irreducible traces. The
generators are pairs of tests matched by the given transfer. -/
def Transfers.ArthurSpan (E : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) : Prop :=
  let T := E.E x (B.P x).sArthur
  let J := {p : (B.group x).IdentityTest × T.Tests // T.Matches p.1.val p.2}
  ∀ f : (B.group x).IdentityTest, (fun π : (B.group x).Irr.{g,r} => (B.group x).theta π f.val) ∈
    Submodule.span ℂ (Set.range (fun j : J => fun π : (B.group x).Irr.{g,r} =>
      (B.group x).theta π j.val.1.val))

namespace SimpleLifts.Assembly
variable {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {places : D.Places}
    (A : SimpleLifts.Assembly places)

/-- The fixed outside factor is indexed after the Arthur shift and is
independent of both the distinguished and auxiliary tests. -/
structure OrdinaryTests (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) {R : PairFactors A.globalization.blocks} (h : R.Signs) where
  odd : Late.OddPairs R
  rows : A.globalization.Rows
  endpoint : B.TrivialEndpoint
  ecr₁ : E.PointECR1 x
  ecr₂ : E.PointECR2 x
  span : E.ArthurSpan x
  aux : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a}
  relations : ∀ v, (aux v).PointECR1 (A.globalization.aux v).key ∧
    (aux v).PointECR2 (A.globalization.aux v).key
  components : ∀ v, Nonempty (A.globalization.jointGroup v).ComponentChoice
  outside : ∀ v y, (M.tensor.coordinates (ofPlace M.F M.X.G (.inr (M.place v)) y)).2 = 1
  factor : A.globalization.Cmp → ℂ
  positive : Nonempty (B.packet x).Occ → 0 < factor 0
  tests :
    let Γ := A.globalization
    ∀ C U' C', M.system.Expansions M.I M.levels M.stable C U' C' →
    ∀ f (t₀ : Γ.Tests), ∃ T, Γ.TransferProduct E aux 1 f t₀ T ∧
      A.StableTest.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M h C'
        (M.tensor.test (Γ.jointTest f t₀)) (fun z => factor (Late.arthur Γ.blocks x.G.kind + z) * T z)

end SimpleLifts.Assembly
end PacketTable

/-- A common assembly, stage and family of tests for each required key. -/
def LocalSystem.OrdinaryPrior (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, L.GlobalCase G ψ →
    ∃ (D : (L.table G.extension).SimpleLifts.{u,v,w,i,g,r,o,0} (G.key ψ)) (places : D.Places)
      (A : PacketTable.SimpleLifts.Assembly places)
      (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
      (R : PairFactors A.globalization.blocks) (h : R.Signs),
      Nonempty (A.OrdinaryTests.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β}
        M (L.transfer G.extension) h)

/-- Stable tests and normalized local transfers yield the fixed-field
comparison and its specialization to the same earlier and discrete fibre. -/
def LateOrdinaryComparisonStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x}
    {places : D.Places} (A : PacketTable.SimpleLifts.Assembly places)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) {R : PairFactors A.globalization.blocks} (h : R.Signs),
    0 < x.G.degree →
    A.OrdinaryTests.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M E h →
      E.row.ECR2 x ∧ ∃ S : A.globalization.FixedStage.{u,v,w,i,g,r,o,a,0,l} E.row,
        S.PlaceData ∧ S.Expansion) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)),
    L.OrdinaryPrior.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} G →
    L.row.EarlierInput.{u,v,w,i,g,r,o,a,0,g,g,g} G

end Langlands.Endoscopy.Classification
