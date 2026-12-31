import Langlands.Endoscopy.Classification.LateUnitaryTransfer
import Langlands.Endoscopy.Classification.LateSiegelDefect
import Langlands.Endoscopy.Classification.OutsideMatching

/-! # Matching ordinary product tests from separate lifts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum

namespace Langlands.Endoscopy.Classification
open GlobalPacket Packet
universe u v w i g r o a d b m n k l j t e p q z c₁ c₂ α β α₀ β₀
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace PacketTable

/-- One product value at a specified component, before multiplying by
an outside factor. Local matches can vary among lifts of the component. -/
def Globalization.LiftValue (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : Γ.AuxTransfers.{u,v,w,i,g,r,o,a})
    (c : ℝ) (f : (B.group x).IdentityTest) (t₀ : Γ.Tests) (y : Γ.Cmp) (v₀ : ℂ) : Prop :=
  ∃ (d₀ : ℂ) (s : Γ.V → ℂ),
    E.TransferValue x (Γ.atPlace.localization.full y.val) f d₀ ∧
    (∀ v, (U v).TransferValue (Γ.aux v).key ((Γ.aux v).localization.full y.val) (t₀ v) (s v)) ∧
    v₀ = d₀ * ((c : ℂ) * ∏ v, s v)

namespace SimpleLifts.Assembly
variable {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {places : D.Places}
    (A : SimpleLifts.Assembly places)

/-- Principal comparison data for the actual transferred class. -/
def PrincipalClass (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    {R : PairFactors A.globalization.blocks} (h : R.Signs) (H : Late.TransferredClass M.Z)
    (value : ℂ) : Prop :=
  letI : Algebra M.F D.E := M.alg
  let Γ := A.globalization
  let ψ := M.embed.parameter Γ.blocks Γ.degree
  (x.G.kind ≠ .unitary ∧
    (Late.SimpleOrigin.{d,n,j,t,c₁,c₂} M.P M.ranks ψ H
      (Late.Slice.scalar (s := Γ.blocks) (k := x.G.kind) *
        (h.epsilon (Late.arthur Γ.blocks x.G.kind).val * value)) ∨
     Late.Siegel.Origin.{u,v,w,i,g,r,o,d,j,t,j,t,k,e,p,q,z,c₁,c₂,n,α₀,β₀}
       A h M.P M.embed M.ranks H value)) ∨
  (x.G.kind = .unitary ∧
    Late.Siegel.UnitaryOrigin.{u,v,w,i,g,r,o,d,j,t,j,t,k,e,p,q,z,c₁,c₂,n,α₀,β₀}
      A h M.P M.embed M.ranks H value)

/-- At one level of the source test give an ordinary transfer for each
datum and local values only for the lifts over that datum. -/
def LiftComparisons (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a})
    {R : PairFactors A.globalization.blocks} (h : R.Signs) (C' : ℝ → M.system.Classes)
    (f : (B.group x).IdentityTest) (t₀ : A.globalization.Tests) (c : ℝ)
    (F₀ : M.X.D.space) (O : A.globalization.Cmp → ℂ) : Prop :=
  let Γ := A.globalization
  let ψ := M.embed.parameter Γ.blocks Γ.degree
  let q₀ := M.transfer.transfer.val
  let s := Late.arthur Γ.blocks x.G.kind
  ∃ (S : Finset (FinitePlace M.F)) (u₀ : M.X.Level S)
      (L : Late.StableLifts.{b,m,n} Γ.blocks x.G.kind M.system S),
    M.X.V ⊆ S ∧ includeLevel u₀ = F₀ ∧ L.original.val ∈ M.system.active S ∧
    ∀ a₀ : L.data, ∃ y : (M.system.Y a₀.val).D.space,
      (M.system.M a₀.val).Matches F₀ y ∧
      (a₀ = L.original → ∃ v₀, Γ.LiftValue E U c f t₀ 0 v₀ ∧
        A.PrincipalClass.{u,v,w,i,g,r,o,d,b,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀} M h
          ⟨M.system.Y a₀.val, q₀ ∘ (M.system.M a₀.val).T.transfer.val, C' (M.P.t ψ) a₀.val, y⟩
          (O s * v₀)) ∧
      (a₀ ≠ L.original → ∃ V : L.orbits.Lift a₀ → ℂ, ∃ σ,
        (∀ r, Γ.LiftValue E U c f t₀ (L.orbits.element a₀ r) (V r)) ∧
        Late.ProperValue.{d,c₁,c₂,n,b} M.P M.ranks ψ M.system q₀ C' a₀.val y σ
          (L.orbits.parts a₀) (fun r => parityCharacter (Late.splitParity R (L.vector a₀ r)))
          (fun r => O (s + L.orbits.element a₀ r) * V r))

end SimpleLifts.Assembly
end PacketTable

/-- Assemble one transfer product from independent lift values, and obtain
matching for the complementary test space on products. -/
def LateLiftMatchingStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x}
    {places : D.Places} (A : PacketTable.SimpleLifts.Assembly places)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a})
    {R : PairFactors A.globalization.blocks} (h : R.Signs),
    let Γ := A.globalization
    E.PointECR1 x → E.PointECR2 x →
    (∀ v, (U v).PointECR1 (Γ.aux v).key ∧ (U v).PointECR2 (Γ.aux v).key) →
    (∀ C U' C', M.system.Expansions M.I M.levels M.stable C U' C' →
      ∀ f t₀ c F₀ O, A.LiftComparisons.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀}
        M E U h C' f t₀ c F₀ O →
        ∃! T, Γ.TransferProduct E U c f t₀ T ∧
          A.StableTest.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,0,c₁,c₂,α,β}
            M h C' F₀ (Γ.withOutside O T)) ∧
    ∀ (S : OutsideSpace M.tensor.away) (adm : M.AdmissibleOutside S)
      (Λ : Γ.Cmp → S.tests →ₗ[ℂ] ℂ),
      (∀ C U' C', M.system.Expansions M.I M.levels M.stable C U' C' →
        ∀ f, (B.group x).IsIdentitySquare f → ∀ t₀ : Γ.Tests,
        (∀ v, (Γ.pointGroup v).IsIdentitySquare (t₀ v)) → ∀ s ∈ S.products,
        ∃ c : ℝ, 0 < c ∧ A.LiftComparisons.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀}
          M E U h C' f t₀ c (M.outsideTest S adm s (Γ.jointTest f t₀)) (fun z => Λ z s)) →
      A.ProductMatching.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,0,c₁,c₂,α,β} M S adm E U h Λ

end Langlands.Endoscopy.Classification
