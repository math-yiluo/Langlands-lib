import Langlands.Endoscopy.Classification.OutsideWitness
import Langlands.Endoscopy.Classification.OutsideMatching
import Langlands.Endoscopy.Classification.LateCutComparison

/-! # Complementary squares from cut comparisons on pure tensors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped Classical
namespace Langlands.Endoscopy.Classification
open GlobalPacket
universe u v w i g r o a d b m n k l j t e p q z c₁ c₂ α β α₀ β₀ b₂ h₂ j₂
namespace PacketTable.SimpleLifts.Assembly
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {places : D.Places} (A : SimpleLifts.Assembly places)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    (S : OutsideSpace M.tensor.away) (hs : M.AdmissibleOutside S)
    {R : PairFactors A.globalization.blocks} (η : R.Signs) (C' : ℝ → M.system.Classes)

/-- One outside vector works for all tuples of variable squares. The
adelic source and its entire component vector use the same combination
of ordered cut comparisons. -/
def CutPairs (Y : (B.group x).IdentityTest → A.globalization.Tests → A.globalization.Cmp → ℂ)
    (s : S.tests) (O : A.globalization.Cmp → ℂ) : Prop :=
  let Γ := A.globalization
  ∀ f, (B.group x).IsIdentitySquare f → ∀ t₀ : Γ.Tests,
    (∀ v, (Γ.pointGroup v).IsIdentitySquare (t₀ v)) →
    (M.outsideTest S hs s (Γ.jointTest f t₀), Γ.withOutside O (Y f t₀)) ∈
      A.cutSpan.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀} M η C'

/-- The variable transfer values are fixed independently of the outside
factors. A vector with the prescribed origin suffices for each pure test. -/
def CutGenerators (E : B.Transfers.{u,v,w,i,g,r,o,a})
    (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a})
    {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] {ν : Measure Z} {I : Type} [Fintype I]
    (P : I → OutsidePlace.{g}) (H : OutsideCoordinates (fun i => (P i).group) M.tensor.away ν)
    (T : OutsideSpace ν) (L : T.TraceData.{h₂,j₂}) : Prop :=
  let Γ := A.globalization
  ∃ Y : (B.group x).IdentityTest → Γ.Tests → Γ.Cmp → ℂ,
    (∀ f, (B.group x).IsIdentitySquare f → ∀ t₀ : Γ.Tests,
      (∀ v, (Γ.pointGroup v).IsIdentitySquare (t₀ v)) →
      ∃ c, 0 < c ∧ Γ.TransferProduct E U c f t₀ (Y f t₀)) ∧
    ∀ (a₀ : ∀ i, (P i).group.IdentityTest) (b₀ : T.roots) (s : S.tests),
      s.val = H.tensor a₀ (T.cross b₀ b₀).val → ∃ O : Γ.Cmp → ℂ,
        A.CutPairs.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀} M S hs η C' Y s O ∧
        O 0 = (∏ i, (P i).value (a₀ i)) *
          (L.d * ∑ i, operatorTrace ((L.R i).act ν (T.cross b₀ b₀).val))

end PacketTable.SimpleLifts.Assembly

/-- Combine the comparison on the span with ordinary positivity on a
single square of the entire complementary space. -/
def OutsideCutsStatement : Prop :=
  LateCutComparisonStatement.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀} →
  OutsideWitnessStatement.{u,v,w,i,g,r,o,b₂,a,h₂,j₂,l,0} →
  OutsideCharacterStatement.{u,v,w,i,g,r,o,b₂,a,h₂,j₂,l} →
  OutsideMultipliersStatement → OutsideEvaluationStatement.{g,l,0} →
  OutsideProductStatement.{u,v,w,i,g,r,o,b₂,a,h₂,j₂,l} →
  OutsideRootStatement.{0} → OutsideRootStatement.{l} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,0} x} {places : D.Places} (A : PacketTable.SimpleLifts.Assembly places)
    (M : A.globalization.HeckeSetup.{u,v,w,i,g,r,o,d,b,l,α,β})
    (S : OutsideSpace M.tensor.away) (hs : M.AdmissibleOutside S)
    {R : PairFactors A.globalization.blocks} (η : R.Signs)
    (F : A.OrdinaryAverage.{u,v,w,i,g,r,o,d,b,m,n,k,l,j,t,e,p,q,z,0,c₁,c₂,α,β} M η)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : A.globalization.AuxTransfers.{u,v,w,i,g,r,o,a})
    {Z : Type} [Group Z] [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z] [MeasurableMul₂ Z] [MeasurableInv Z]
    {ν : Measure Z} [ν.IsHaarMeasure] [SigmaFinite ν] [ν.IsInvInvariant]
    {I : Type} [Fintype I] (P : I → OutsidePlace.{g}) [∀ i, SigmaFinite (P i).group.haar]
    (H : OutsideCoordinates (fun i => (P i).group) M.tensor.away ν)
    (T : OutsideSpace ν) (L : T.TraceData.{h₂,j₂}),
    H.Covers → S.tests = H.testSpan T → H.Admits S T (fun i => (P i).level) →
    (∀ i₀, (P i₀).Source.{u,v,w,i,g,r,o,b₂,a}) →
    A.CutGenerators.{u,v,w,i,g,r,o,a,d,b,m,n,k,l,j,t,e,p,q,z,c₁,c₂,α,β,α₀,β₀,h₂,j₂}
      M S hs η F.C' E U P H T L →
    ∃ O : A.globalization.Cmp → ℂ, O 0 ≠ 0 ∧ A.globalization.OutsideSquares E U η O

end Langlands.Endoscopy.Classification
