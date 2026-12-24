import Langlands.Endoscopy.Classification.ResidualDescent
import Langlands.Endoscopy.Classification.ResidualDeterminant
import Langlands.Analysis.Local.ProductModularCharacter
import Langlands.Representation.Aubert.General.SemidirectModularCharacter

/-! # Normalization and the residual character comparison in product coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory MeasureTheory.Measure HarmonicAnalysis SimultaneousTransfer ECR.Parabolic
open scoped ComplexConjugate Classical NNReal
universe u v w i g r o a l

namespace ParabolicModel.Coordinates
open Langlands.Aubert.General
variable {L : LocalGroup.{g}} {Y : Type g} [Group Y] [TopologicalSpace Y]
    [MeasurableSpace Y] [IsTopologicalGroup Y]
    [NonarchimedeanGroup L.X] [SecondCountableTopology L.X]
    {P : ParabolicModel L.X Y} {dy : Measure Y} (C : P.Coordinates dy)
attribute [local instance] lcM

include C in
/-- The radical half character in the chart is the required positive square
root of the parabolic modular character when the Levi is unimodular. -/
theorem normalized [LocallyCompactSpace Y]
    (hg : ∀ z : L.X, modularCharacter z = 1) (hy : ∀ y : Y, modularCharacter y = 1) :
    P.Normalized L := by
  let : LocallyCompactSpace P.P := P.closed.locallyCompactSpace
  let : LocallyCompactSpace C.U := C.closedU.locallyCompactSpace
  have hp : Continuous C.decomp.projection := by
    have e : C.decomp.projection = fun q => C.e.symm (P.project q) := by
      funext q
      rw [C.project, C.e.symm_apply_apply]
    rw [e]
    exact C.e.symm.continuous.comp P.contProject
  have hm : ∀ m : C.M, modularCharacter m = 1 := fun m =>
    (modularCharacter_continuousMulEquiv C.e m).symm.trans (hy _)
  have hu : ∀ z : C.U, HaarModulus.normalizerCharacter C.U
      ⟨z, Subgroup.le_normalizer z.property⟩ = 1 := by
    intro z
    simpa only [HaarModulus.closedNormalizerCharacter_eq] using C.unimodular z
  refine ⟨C.compact, hg, fun q => ?_⟩
  rw [C.decomp.modularCharacter_eq_restrictCharacter_of_unimodular hp hm hu q,
    C.half, HaarModulus.closedHalfCharacter_eq, HaarModulus.halfCharacter_apply,
    Complex.conj_ofReal, ← Complex.ofReal_mul, ← NNReal.coe_mul, NNReal.mul_self_sqrt]

include C in
/-- Product version for a finite string of GL groups and one residual group. -/
theorem normalized_product {ι : Type} [Fintype ι] (A : ι → LocalGroup.{g}) (H : LocalGroup.{g})
    (e : Y ≃ₜ* ((∀ j, (A j).X) × H.X)) [LocallyCompactSpace Y]
    (hg : ∀ z : L.X, modularCharacter z = 1)
    (ha : ∀ j (z : (A j).X), modularCharacter z = 1)
    (hh : ∀ z : H.X, modularCharacter z = 1) : P.Normalized L := by
  apply C.normalized hg
  intro y
  rw [← modularCharacter_continuousMulEquiv e y, ProductMeasure.modularCharacter_prod,
    ProductMeasure.modularCharacter_pi, hh]
  simp [ha]

end ParabolicModel.Coordinates

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} (R : D.Operators)

/-- On the self-dual presentations use the parabolic already chosen for the
intertwining operators, with the same unimodularity inputs. -/
theorem Transfers.Operators.normalized_of_coordinates (q : B.Presentation x)
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    {dy : Measure (R.linear.Levi q)} (C : (R.model q).Coordinates dy)
    (hg : ∀ z : (B.group x).X, modularCharacter z = 1)
    (ha : ∀ j (z : (R.linear.group (B.C.dim (q.gl j))).X), modularCharacter z = 1)
    (hh : ∀ z : (B.group q.residual).X, modularCharacter z = 1) :
    (R.model q).Normalized (B.group x) :=
  C.normalized_product (fun j => R.linear.group (B.C.dim (q.gl j)))
    (B.group q.residual) (ContinuousMulEquiv.refl _) hg ha hh

namespace ProperInduction
variable (q : B.ProperInduction x)
    [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
    [SecondCountableTopology (B.group q.residual).X]
    [∀ j, SecondCountableTopology (R.linear.group (B.C.dim (q.gl j))).X]

/-- Geometric and test data on a proper presentation. The packet information
for determinant twisting is recorded only as vanishing on one component. -/
structure ResidualChart where
  model : ParabolicModel (B.group x).X (q.Levi R.linear)
  chart : q.MatrixChart.{u,v,w,i,g,r,o,l} R.linear model
  tests : chart.LinkedTests D
  small : B.DetSupport q.residual
  large : B.DetSupport x

namespace ResidualChart
variable {q R} (C : q.ResidualChart.{u,v,w,i,g,r,o,a,l} R)

omit [SecondCountableTopology (B.group q.residual).X] in
theorem normalized (hg : ∀ z : (B.group x).X, modularCharacter z = 1)
    (ha : ∀ j (z : (R.linear.group (B.C.dim (q.gl j))).X), modularCharacter z = 1)
    (hh : ∀ z : (B.group q.residual).X, modularCharacter z = 1) :
    C.model.Normalized (B.group x) :=
  C.chart.coords.normalized_product (fun j => R.linear.group (B.C.dim (q.gl j)))
    (B.group q.residual) (ContinuousMulEquiv.refl _) hg ha hh

include C in
/-- Produce the matrix, its character calculation on packet support, and the
transfer and determinant comparisons before invoking unitarity. -/
theorem formula (det : PacketDeterminationStatement.{u,v,w,i,g,max g r,o})
    (ht : B.TrivialEndpoint) (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (hg : ∀ z : (B.group x).X, modularCharacter z = 1)
    (ha : ∀ j (z : (R.linear.group (B.C.dim (q.gl j))).X), modularCharacter z = 1)
    (hh : ∀ z : (B.group q.residual).X, modularCharacter z = 1) :
    B.HasDetAction q.residual ∧ B.HasDetAction x ∧
    ∃ (P : ParabolicModel (B.group x).X (q.Levi R.linear))
      (A : GeneralLinearData.{u,v,w,l} B.C q.glBlocks) (I : q.MatrixOfClasses)
      (J : Induction A B.S (B.P q.residual) (B.P x) I),
      P.Normalized (B.group x) ∧ q.InductionTrace R.linear P J ∧ q.TransferTests D J := by
  have hs : B.EvenAction q.residual :=
    (evenAction_iff_detSupport det ht hd (fun _ _ => inferInstance)).mpr C.small
  have hb : B.EvenAction x :=
    (evenAction_iff_detSupport det ht hd (fun _ _ => inferInstance)).mpr C.large
  exact ⟨hs.hasDetAction,hb.hasDetAction,C.model,C.chart.data,C.chart.matrix,C.chart.induction ord,
    C.normalized hg ha hh,(C.chart.compatible ord).inductionTrace ord,
    (C.chart.transfer_iff ord D).mpr C.tests⟩

end ResidualChart
end ProperInduction
end PacketTable
end Langlands.Endoscopy.Classification
