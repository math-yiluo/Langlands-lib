import Langlands.Endoscopy.Classification.LateCutComparison
import Langlands.Endoscopy.Classification.OutsideMatching
import Langlands.Endoscopy.Classification.LateOrbitalTransfer

/-! # Restricted comparison from ordered products with a varying outside test -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexOrder
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeSpectrum
namespace Langlands.Endoscopy.Classification
open GlobalPacket
universe u v w i g r o a d b m n k l j t e p q z c₁ c₂ α β α₀ β₀
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.SimpleLifts.Assembly
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {places : D.Places}
    (A : SimpleLifts.Assembly places)

/-- Local relations, matching at the Arthur element and a common space
of admissible outside tests on the fixed adelic coordinates. -/
structure CutTests (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) {R : PairFactors A.globalization.blocks} (h : R.Signs) where
  odd : Late.OddPairs R
  rows : A.globalization.Rows
  endpoint : B.TrivialEndpoint
  ecr₁ : E.PointECR1 x
  ecr₂ : E.PointECR2 x
  orbital : E.OrbitalMatch x (B.P x).sArthur
  aux : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a}
  relations : ∀ v, (aux v).PointECR1 (A.globalization.aux v).key ∧
    (aux v).PointECR2 (A.globalization.aux v).key
  components : ∀ v, Nonempty (A.globalization.jointGroup v).ComponentChoice
  outside : ∀ v y, (M.tensor.coordinates (ofPlace M.F M.X.G (.inr (M.place v)) y)).2 = 1
  S : OutsideSpace M.tensor.away
  adm : M.AdmissibleOutside S

namespace CutTests
variable {A} {M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β}}
    {E : B.Transfers.{u,v,w,i,g,r,o,a}} {R : PairFactors A.globalization.blocks} {h : R.Signs}
    (P : A.CutTests M E h)

/-- At fixed variable tests the joint test and its list of values are
linear in the complementary test and complementary vector together. -/
def pairMap (f : (B.group x).IdentityTest) (t₀ : A.globalization.Tests)
    (T : A.globalization.Cmp → ℂ) :
    P.S.tests × (A.globalization.Cmp → ℂ) →ₗ[ℂ] M.X.D.space × (A.globalization.Cmp → ℂ) where
  toFun p := (M.outsideTest P.S P.adm p.1 (A.globalization.jointTest f t₀),
    A.globalization.withOutside p.2 T)
  map_add' _ _ := Prod.ext (Subtype.ext (funext fun _ => mul_add _ _ _))
    (funext fun _ => add_mul _ _ _)
  map_smul' c _ := Prod.ext (Subtype.ext (funext fun _ => mul_left_comm _ c _))
    (funext fun _ => mul_assoc c _ _)

variable (O : A.OrdinaryAverage.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,0,c₁,c₂,α,β} M h)

/-- One vector must work for all variable tests, including nonsquares. -/
def pairs (Y : (B.group x).IdentityTest → A.globalization.Tests → A.globalization.Cmp → ℂ) :
    Submodule ℂ (P.S.tests × (A.globalization.Cmp → ℂ)) :=
  ⨅ f, ⨅ t₀, (A.cutSpan.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀}
    M h O.C').comap (P.pairMap f t₀ (Y f t₀))

/-- Only the shifted origin is prescribed by a linear functional. -/
def Generates : Prop :=
  ∃ (Y : (B.group x).IdentityTest → A.globalization.Tests → A.globalization.Cmp → ℂ)
    (Λ : P.S.tests →ₗ[ℂ] ℂ),
    (∀ f t₀, A.globalization.TransferProduct E P.aux 1 f t₀ (Y f t₀)) ∧
    (Nonempty (B.packet x).Occ → ∃ s ∈ P.S.products, Λ s ≠ 0) ∧
    P.S.products ≤ Submodule.span ℂ {s | ∃ w : A.globalization.Cmp → ℂ,
      (s,w) ∈ P.pairs.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀} O Y ∧ w 0 = Λ s}

/-- The input after selection of the common square. -/
def Selected (u₀ : P.S.roots) (w₀ : A.globalization.Cmp → ℂ) : Prop :=
  (Nonempty (B.packet x).Occ → w₀ 0 ≠ 0) ∧
  ∃ Y, (∀ f t₀, A.globalization.TransferProduct E P.aux 1 f t₀ (Y f t₀)) ∧
    (P.S.cross u₀ u₀,w₀) ∈ P.pairs.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀} O Y

/-- Fix the field, places, spectral data and class. The new outside
square changes the joint test map in the tensor. -/
def stage (u₀ : P.S.roots) (Z : A.globalization.Factors)
    (hm : (A.globalization.fibre (D := E.row) (A.globalization.packetSlice Z)).Matched)
    (hc : A.globalization.PacketIdentity Z (fun f t₀ =>
      M.P.form M.transfer.transfer.val O.C
        (M.embed.parameter A.globalization.blocks A.globalization.degree)
        (M.outsideTest P.S P.adm (P.S.cross u₀ u₀) (A.globalization.jointTest f t₀)))) :
    A.globalization.FixedStage.{u,v,w,i,g,r,o,a,0,l} E.row where
  F := M.F
  fixed := M.fixed
  place := M.place
  injective := M.injective
  above := M.above
  stage := M.X
  localPoints := M.localPoints
  Y := M.Y
  tensor := (M.withRoot P.S P.adm u₀).tensor
  local_eq := M.local_eq
  regular := M.regular
  right := M.right
  sigma := M.sigma
  discrete := M.discrete
  Q := ↥(M.Z.U.CA M.Z.D)
  q := M.transfer.transfer.val
  radius := M.P.t (M.embed.parameter A.globalization.blocks A.globalization.degree)
  classValue := M.P.c (M.embed.parameter A.globalization.blocks A.globalization.degree)
  trace := M.P.form M.transfer.transfer.val O.C
    (M.embed.parameter A.globalization.blocks A.globalization.degree)
  isTrace := O.trace
  rows := P.rows
  factors := Z
  matched := hm
  compared := hc

/-- Both identities use the same square and the same class expansion. -/
def Realized (u₀ : P.S.roots) : Prop :=
  ∃ (Z : A.globalization.Factors) (hm : _) (hc : _),
    (P.stage O u₀ Z hm hc).PlaceData ∧ (P.stage O u₀ Z hm hc).Expansion

end CutTests
end PacketTable.SimpleLifts.Assembly

/-- Use one common globalization for all of the data at each global case. -/
def LocalSystem.CutPrior (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, L.GlobalCase G ψ →
    ∃ (D : (L.table G.extension).SimpleLifts.{u,v,w,i,g,r,o,0} (G.key ψ)) (places : D.Places)
      (A : PacketTable.SimpleLifts.Assembly places)
      (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
      (R : PairFactors A.globalization.blocks) (h : R.Signs) (P : A.CutTests M (L.transfer G.extension) h),
      ∀ O, P.Generates.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀} O

/-- Construct the fixed stage with its spectral expansion. Specializing at
every required parameter gives the earlier and discrete conclusions together. -/
def LateCutInputStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x}
    {places : D.Places} (A : PacketTable.SimpleLifts.Assembly places)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) {R : PairFactors A.globalization.blocks} (h : R.Signs),
    0 < x.G.degree →
    ∀ P : A.CutTests M E h,
      E.row.ECR2 x ∧
      Nonempty (A.OrdinaryAverage.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,0,c₁,c₂,α,β} M h) ∧
      ∀ O, (P.Generates.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀} O →
        ∃ u₀ w₀, P.Selected.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀} O u₀ w₀) ∧
      ∀ u₀ w₀, P.Selected.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀} O u₀ w₀ →
        (Nonempty (B.packet x).Occ → 0 < w₀ 0) ∧ P.Realized O u₀) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)),
    L.CutPrior.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀} G →
    L.row.EarlierInput.{u,v,w,i,g,r,o,a,0,g,g,g} G

end Langlands.Endoscopy.Classification
