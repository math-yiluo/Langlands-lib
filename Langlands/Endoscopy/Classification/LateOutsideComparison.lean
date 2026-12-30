import Langlands.Endoscopy.Classification.LateOrbitalTransfer
import Langlands.Endoscopy.Classification.OutsideSquares

/-! # Comparison with orbital matching and a nonvanishing outside factor -/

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

namespace SimpleLifts.Assembly
variable {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {places : D.Places}
    (A : SimpleLifts.Assembly places)

/-- Individual stable tests for any unscaled local transfer product. Its existence
and the sign of the fixed factor at the shifted origin are conclusions. -/
structure OrbitalTests (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) {R : PairFactors A.globalization.blocks} (h : R.Signs) where
  odd : Late.OddPairs R
  rows : A.globalization.Rows
  endpoint : B.TrivialEndpoint
  ecr₁ : E.PointECR1 x
  ecr₂ : E.PointECR2 x
  orbital : E.OrbitalMatches x
  aux : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a}
  products : ∀ v, (aux v).OrbitalMatches (A.globalization.aux v).key
  relations : ∀ v, (aux v).PointECR1 (A.globalization.aux v).key ∧
    (aux v).PointECR2 (A.globalization.aux v).key
  components : ∀ v, Nonempty (A.globalization.jointGroup v).ComponentChoice
  outside : ∀ v y, (M.tensor.coordinates (ofPlace M.F M.X.G (.inr (M.place v)) y)).2 = 1
  factor : A.globalization.Cmp → ℂ
  nonzero : Nonempty (B.packet x).Occ → factor 0 ≠ 0
  tests :
    let Γ := A.globalization
    ∀ C U' C', M.system.Expansions M.I M.levels M.stable C U' C' →
    ∀ f (t₀ : Γ.Tests) T, Γ.TransferProduct E aux 1 f t₀ T →
      A.StableTest.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M h C'
        (M.tensor.test (Γ.jointTest f t₀)) (Γ.withOutside factor T)

end SimpleLifts.Assembly
end PacketTable

/-- Orbital matching and individual stable terms on a common assembly at every required key. -/
def LocalSystem.OrbitalPrior (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, L.GlobalCase G ψ →
    ∃ (D : (L.table G.extension).SimpleLifts.{u,v,w,i,g,r,o,0} (G.key ψ)) (places : D.Places)
      (A : PacketTable.SimpleLifts.Assembly places)
      (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
      (R : PairFactors A.globalization.blocks) (h : R.Signs),
      Nonempty (A.OrbitalTests.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β}
        M (L.transfer G.extension) h)

/-- At each key recover unique transfer products and ordinary tests, then
specialize to the earlier and discrete comparison on one fibre. -/
def LateOutsideComparisonStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x}
    {places : D.Places} (A : PacketTable.SimpleLifts.Assembly places)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) {R : PairFactors A.globalization.blocks} (h : R.Signs),
    0 < x.G.degree →
    ∀ P : A.OrbitalTests.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M E h,
      (∀ f t₀, ∃! T, A.globalization.TransferProduct E P.aux 1 f t₀ T) ∧
      (Nonempty (B.packet x).Occ → 0 < P.factor 0) ∧
      Nonempty (A.OrdinaryTests.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} M E h)) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)),
    L.OrbitalPrior.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,s₀,c₁,c₂,α,β} G →
    L.row.EarlierInput.{u,v,w,i,g,r,o,a,0,g,g,g} G

end Langlands.Endoscopy.Classification
