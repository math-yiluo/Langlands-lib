import Langlands.Endoscopy.Classification.LateChartInput
import Langlands.Endoscopy.Classification.LateSquareSpan

/-! # Normalized local transfer on the variable square tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped Classical
namespace Langlands.Endoscopy.Classification
open GlobalPacket PacketTable PacketTable.SimpleLifts HarmonicAnalysis
universe u v w i g r o a d m n k j t e p q z c₁ c₂ α₀ β₀ h₂ j₂

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace PacketTable

/-- Pair with the localized component after translating by the local Arthur element. -/
def shiftedDistribution (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (y : (B.P x).family.Full) : Distribution (B.group x).X :=
  (↑(B.pointIndex (B.P x).group) : ℂ)⁻¹ •
    ∑ j : (B.packet x).Occ, (B.packet x).pairing j
      (y + (B.P x).family.centralRelations.mkQ (B.P x).sArthur) •
        (B.group x).theta ((B.packet x).label j)

namespace Globalization
variable (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)

def jointDistribution (z : Γ.Cmp) : ∀ v, Distribution (Γ.jointGroup v).X
  | none => B.shiftedDistribution x (Γ.atPlace.localization.full z.val)
  | some v => (Γ.aux v).table.shiftedDistribution (Γ.aux v).key
      ((Γ.aux v).localization.full z.val)

def variableProduct (f : (B.group x).IdentityTest) (t₀ : Γ.Tests) (z : Γ.Cmp) : ℂ :=
  ∏ v, Γ.jointDistribution z v (Γ.jointTest f t₀ v).val

end Globalization

namespace SimpleLifts
variable {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places}

/-- On a pure complementary test, only the outside vector has to be uniform
in the variable squares. The normalized transfer witnesses may be chosen afresh. -/
def Assembly.NormalizedSquares (A : Assembly T)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,0,0,0,0})
    (S : OutsideSpace M.tensor.away) (adm : M.AdmissibleOutside S)
    {J : PairFactors A.globalization.blocks} (sgn : J.Signs) (C' : ℝ → M.system.Classes)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a})
    {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {ν : Measure Z} {I : Type} [Fintype I]
    (p₀ : I → OutsidePlace.{g}) (H : OutsideCoordinates (fun i => (p₀ i).group) M.tensor.away ν)
    (T₀ : OutsideSpace ν) (L : T₀.TraceData.{h₂,j₂}) : Prop :=
  let Γ := A.globalization
  ∀ (a₀ : ∀ i, (p₀ i).group.IdentityTest) (b₀ : T₀.roots) (s : S.tests),
    s.val = H.tensor a₀ (T₀.cross b₀ b₀).val → ∃ w₀ : Γ.Cmp → ℂ,
      (∀ f, (B.group x).IsIdentitySquare f → ∀ t₀ : Γ.Tests,
        (∀ v, (Γ.pointGroup v).IsIdentitySquare (t₀ v)) →
        ∃ Y, Γ.TransferProduct E U 1 f t₀ Y ∧
          (M.outsideTest S adm s (Γ.jointTest f t₀), Γ.withOutside w₀ Y) ∈
            A.cutSpan.{u,v,w,i,g,r,o,d,0,m,n,k,0,j,t,e,p,q,z,c₁,c₂,0,0,α₀,β₀} M sgn C') ∧
      w₀ 0 = (∏ i, (p₀ i).value (a₀ i)) *
        (L.d * ∑ i, operatorTrace ((L.R i).act ν (T₀.cross b₀ b₀).val))

end SimpleLifts
end PacketTable

/-- Local matching supplies the normalized product, and the point relations
force its value. This makes simultaneous generation on squares sufficient. -/
def LateSquareProductsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (E : B.Transfers.{u,v,w,i,g,r,o,a}),
    E.OrbitalMatches x → E.PointECR1 x → E.PointECR2 x →
    ∀ (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x) (U : Γ.AuxTransfers.{u,v,w,i,g,r,o,a}),
      (∀ v, (U v).OrbitalMatches (Γ.aux v).key) →
      (∀ v, (U v).PointECR1 (Γ.aux v).key ∧ (U v).PointECR2 (Γ.aux v).key) →
      (∀ f t₀ Y, Γ.TransferProduct E U 1 f t₀ Y ↔ Y = Γ.variableProduct f t₀) ∧
      (0 < x.G.degree →
        ∀ (M : Γ.HeckeSetup.{u,v,w,i,g,r,o,d,0,0,0,0})
          (S : OutsideSpace M.tensor.away) (adm : M.AdmissibleOutside S)
          (V : Submodule ℂ (M.X.D.space × (Γ.Cmp → ℂ))) (s : S.tests) (w₀ : Γ.Cmp → ℂ),
          (∀ f, (B.group x).IsIdentitySquare f → ∀ t₀ : Γ.Tests,
            (∀ v, (Γ.pointGroup v).IsIdentitySquare (t₀ v)) →
            ∃ Y, Γ.TransferProduct E U 1 f t₀ Y ∧
              (M.outsideTest S adm s (Γ.jointTest f t₀), Γ.withOutside w₀ Y) ∈ V) →
          ∀ f t₀, (M.outsideTest S adm s (Γ.jointTest f t₀),
            Γ.withOutside w₀ (Γ.variableProduct f t₀)) ∈ V)

/-- Specialization to the joint span of the ordered cut comparisons. -/
def LateSquareGeneratorsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {T : D.Places} (A : Assembly T)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,0,0,0,0})
    (S : OutsideSpace M.tensor.away) (adm : M.AdmissibleOutside S)
    {J : PairFactors A.globalization.blocks} (sgn : J.Signs) (C' : ℝ → M.system.Classes)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a}),
    0 < x.G.degree → E.OrbitalMatches x → E.PointECR1 x → E.PointECR2 x →
    (∀ v, (U v).OrbitalMatches (A.globalization.aux v).key) →
    (∀ v, (U v).PointECR1 (A.globalization.aux v).key ∧
      (U v).PointECR2 (A.globalization.aux v).key) →
    ∀ {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
      [SecondCountableTopology Z] {ν : Measure Z} {I : Type} [Fintype I]
      (p₀ : I → OutsidePlace.{g}) (H : OutsideCoordinates (fun i => (p₀ i).group) M.tensor.away ν)
      (T₀ : OutsideSpace ν) (L : T₀.TraceData.{h₂,j₂}),
      A.NormalizedSquares.{u,v,w,i,g,r,o,a,d,m,n,k,j,t,e,p,q,z,c₁,c₂,α₀,β₀,h₂,j₂}
        M S adm sgn C' E U p₀ H T₀ L ↔
      A.AllGenerators.{u,v,w,i,g,r,o,a,d,m,n,k,j,t,e,p,q,z,c₁,c₂,α₀,β₀,h₂,j₂}
        M S adm sgn C' E U p₀ H T₀ L

def LateSquareComparisonStatement : Prop :=
  LateSquareProductsStatement.{u,v,w,i,g,r,o,a,d} ∧
    LateSquareGeneratorsStatement.{u,v,w,i,g,r,o,a,d,m,n,k,j,t,e,p,q,z,c₁,c₂,α₀,β₀,h₂,j₂}

end Langlands.Endoscopy.Classification
