import Langlands.Endoscopy.Classification.LateCutGrid

/-! # From ordered local grids and principal matches to ordinary transfer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 7000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped Classical CategoryTheory.MonObj
open Langlands.Global Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Analysis.OperatorIdeals
namespace Langlands.Endoscopy.Classification
open GlobalPacket PacketTable PacketTable.SimpleLifts
universe u v w i g r o a d m n k j t e p q z c₁ c₂ α₀ β₀ h₂ j₂

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace PacketTable

/-- Only the twisted principal match is used in this value. -/
def Transfers.PrincipalFactor (E : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (f : (B.group x).IdentityTest) (d : ℂ) : Prop :=
  ∃ h, (E.L x).matching (E.L x).principal h f ∧ d = (E.L x).extendedTheta h

namespace Globalization
variable {Γ : B.Globalization.{u,v,w,i,g,r,o,0} x}

/-- The lower formulas and block identifications are indexed by actual
fitting labels. Only the paired tensor and outside scalar are matched. -/
structure HeckeSetup.GridLifts (M : Γ.HeckeSetup.{u,v,w,i,g,r,o,d,0,0,0,0})
    (Q : Late.ProductFibre M.P M.ranks (M.embed.parameter Γ.blocks Γ.degree))
    (R : PairFactors Γ.blocks) {J : Type n} (cut : J → Late.blockCuts Γ.blocks x.G.kind)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : Γ.AuxTransfers.{u,v,w,i,g,r,o,a})
    (f : (B.group x).IdentityTest) (t₀ : Γ.Tests) (w₀ : Γ.Cmp → ℂ) where
  label : J → Q.Selected
  L : ∀ i : Q.Selected, Late.LowerBlocks.{d,c₁} (Q.left i.val) Γ.c
  N : ∀ i : Q.Selected, Late.LowerBlocks.{d,c₂} (Q.right i.val) Γ.c
  left : ∀ i, (L i).Stable x.G.kind
  right : ∀ i, (N i).Stable (Late.minusKind x.G.kind)
  lift : ∀ i, (L i).Lift × (N i).Lift ≃ {p // label p = i}
  plus : ∀ i a b, Late.CutSide (cut (lift i (a,b)).val) 0 M.embed
    ((L i).embed.relabel (Q.left i.val).τ) R ((L i).roots a)
  minus : ∀ i a b, Late.CutSide (cut (lift i (a,b)).val) 1 M.embed
    ((N i).embed.relabel (Q.right i.val).τ) R ((N i).roots b)
  grid : ∀ i a b, let c := cut (lift i (a,b)).val
    (Q.tests i.val, w₀ (Late.arthur Γ.blocks x.G.kind + Late.barCut Γ.blocks x.G.kind c)) ∈
      Γ.gridSpan E U c f t₀ ((L i).transfer a) ((N i).transfer b)

end Globalization

namespace SimpleLifts.Assembly
variable {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places} (A : Assembly T)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,0,0,0,0})
    {J : PairFactors A.globalization.blocks} (sgn : J.Signs) (C' : ℝ → M.system.Classes)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a})

/-- The principal term uses actual principal matches at the variable places.
Each proper datum has its own lower tensors for the ordered lifts. -/
def GridTransfers (f : (B.group x).IdentityTest) (t₀ : A.globalization.Tests)
    (F₀ : M.X.D.space) (w₀ : A.globalization.Cmp → ℂ) : Prop :=
  let Γ := A.globalization
  let ψ := M.embed.parameter Γ.blocks Γ.degree
  let q₀ := M.transfer.transfer.val
  ∃ (S : Finset (FinitePlace M.F)) (u₀ : M.X.Level S)
      (L : Late.BlockLifts.{0,m,n} Γ.blocks x.G.kind M.system S),
    M.X.V ⊆ S ∧ includeLevel u₀ = F₀ ∧ L.Classified ∧ L.original.val ∈ M.system.active S ∧
    ∀ a₀ : L.data, ∃ y : (M.system.Y a₀.val).D.space,
      (M.system.M a₀.val).Matches F₀ y ∧
      (a₀ = L.original → ∃ (d₀ : ℂ) (v₀ : Γ.V → ℂ), E.PrincipalFactor x f d₀ ∧
        (∀ v, (U v).PrincipalFactor (Γ.aux v).key (t₀ v) (v₀ v)) ∧
        A.PrincipalClass.{u,v,w,i,g,r,o,d,0,n,k,0,j,t,e,p,q,z,c₁,c₂,0,0,α₀,β₀} M sgn
          ⟨M.system.Y a₀.val, q₀ ∘ (M.system.M a₀.val).T.transfer.val, C' (M.P.t ψ) a₀.val, y⟩
          (w₀ (Late.arthur Γ.blocks x.G.kind) * (d₀ * ∏ v, v₀ v))) ∧
      (a₀ ≠ L.original → ∃ (σ : HeckeData.Symmetries M.F (M.system.Y a₀.val).G)
        (P : Late.ClassProduct M.P M.ranks (M.P.t ψ) (M.P.c ψ) (Y := M.system.Y a₀.val) σ
          (q₀ ∘ (M.system.M a₀.val).T.transfer.val) (C' (M.P.t ψ) a₀.val))
        (hy : y.val ∈ (M.system.Y a₀.val).D.symmetric σ),
        Nonempty (M.GridLifts.{u,v,w,i,g,r,o,a,d,n,c₁,c₂}
          (P.fibre (ψ := ψ) ⟨y.val,hy⟩) J (L.cut a₀) E U f t₀ w₀))

end SimpleLifts.Assembly
end PacketTable

/-- Recover the ordered comparison and then the simultaneous comparison on
all variable tests from ordinary matching data on variable squares. -/
def LateGridComparisonStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places} (A : Assembly T)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,0,0,0,0})
    {J : PairFactors A.globalization.blocks} (sgn : J.Signs) (C' : ℝ → M.system.Classes)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a}),
    E.PointECR1 x → E.PointECR2 x →
    (∀ v, (U v).PointECR1 (A.globalization.aux v).key ∧ (U v).PointECR2 (A.globalization.aux v).key) →
    let Γ := A.globalization
    let matchGrid := A.GridTransfers.{u,v,w,i,g,r,o,a,d,m,n,k,j,t,e,p,q,z,c₁,c₂,α₀,β₀} M sgn C' E U
    (∀ f t₀ F₀ w₀, matchGrid f t₀ F₀ w₀ →
      A.CutComparison.{u,v,w,i,g,r,o,d,0,m,n,k,0,j,t,e,p,q,z,c₁,c₂,0,0,α₀,β₀}
        M sgn C' F₀ (Γ.withOutside w₀ (Γ.variableProduct f t₀))) ∧
    (0 < x.G.degree → E.OrbitalMatches x → (∀ v, (U v).OrbitalMatches (Γ.aux v).key) →
      ∀ (S : OutsideSpace M.tensor.away) (adm : M.AdmissibleOutside S)
        {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
        [SecondCountableTopology Z] {ν : Measure Z} {I : Type} [Fintype I]
        (p₀ : I → OutsidePlace.{g}) (H : OutsideCoordinates (fun i => (p₀ i).group) M.tensor.away ν)
        (T₀ : OutsideSpace ν) (L : T₀.TraceData.{h₂,j₂}),
      (∀ (a₀ : ∀ i, (p₀ i).group.IdentityTest) (b₀ : T₀.roots) (s : S.tests),
        s.val = H.tensor a₀ (T₀.cross b₀ b₀).val → ∃ w₀ : Γ.Cmp → ℂ,
          (∀ f, (B.group x).IsIdentitySquare f → ∀ t₀ : Γ.Tests,
            (∀ v, (Γ.pointGroup v).IsIdentitySquare (t₀ v)) →
            (M.outsideTest S adm s (Γ.jointTest f t₀), w₀) ∈
              Submodule.span ℂ {p | matchGrid f t₀ p.1 p.2}) ∧
          w₀ 0 = (∏ i, (p₀ i).value (a₀ i)) *
            (L.d * ∑ i, operatorTrace ((L.R i).act ν (T₀.cross b₀ b₀).val))) →
      A.AllGenerators.{u,v,w,i,g,r,o,a,d,m,n,k,j,t,e,p,q,z,c₁,c₂,α₀,β₀,h₂,j₂}
        M S adm sgn C' E U p₀ H T₀ L)

end Langlands.Endoscopy.Classification
