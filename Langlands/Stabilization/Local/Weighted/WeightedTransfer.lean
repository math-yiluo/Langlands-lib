import Langlands.Analysis.Local.HaarLine
import Langlands.Stabilization.Local.Weighted.EndoscopicIndex
import Langlands.Stabilization.Local.Weighted.WeightedGerm

/-! # Transfer sums for weighted integrals and their germs -/

noncomputable section
open Filter MeasureTheory
open scoped TensorProduct
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w x

namespace Langlands.Stabilization.Local.Weighted

/-- A target datum together with its stable test space and transfer on the
invariant quotient, specified by the matching rows on regular classes. -/
structure WeightedTransfer (B : Tests.{u,v}) (W : Type w) [Group W] [TopologicalSpace W] where
  dual : TwistedMatrixLGroup W
  cocycle : W → ComplexGL dual.n
  datum : EndoscopicDatum dual cocycle
  target : Tests.{u,v}
  rows : Matching B target
  transfer : B.Q →ₗ[ℂ] target.Q
  isTransfer : rows.IsTransfer transfer

variable {A B : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
  {ι : Type x} [Fintype ι] (E : ι → WeightedTransfer B W)

/-- Transferred sum over the effective endoscopic parameters. `m` is the
center index of the source Levi datum, equal to one in the stable recursion. -/
def endoscopicWeighted (m : ℕ) (S : ∀ i, Dist A →ₗ[ℂ] Dist (E i).target) :
    Dist A →ₗ[ℂ] Dist B :=
  ∑ i, endoscopicFactor (E i).datum.IsElliptic m (matrixCenterIndex (E i).datum) •
    (E i).transfer.dualMap.comp (S i)

/-- The induction step of MW II.1.10(8). Here the indices exclude the identity
parameter. Each smaller stable integral acts on its stable test quotient. -/
def stableWeighted (I : Dist A →ₗ[ℂ] Dist B) (S : ∀ i, Dist A →ₗ[ℂ] Dist (E i).target) :
    Dist A →ₗ[ℂ] Dist B :=
  I - endoscopicWeighted E 1 S

/-- MW II.2.4(1), using the ordinary weighted germ and the smaller stable germs. -/
def stableWeightedGerm (F : Filter (Dist A)) (g : Dist A →ₗ[ℂ] Dist B)
    (h : ∀ i, Dist A →ₗ[ℂ] Dist (E i).target) : Germ F (Dist B) :=
  ↑(⇑(stableWeighted E g h))

/-- MW II.2.6(2) on the source Levi datum. -/
def endoscopicWeightedGerm (F : Filter (Dist A)) (m : ℕ)
    (h : ∀ i, Dist A →ₗ[ℂ] Dist (E i).target) : Germ F (Dist B) :=
  ↑(⇑(endoscopicWeighted E m h))

/-- A weighted functional in explicit Haar lines, from its expression in
the input measure coordinates `μ` and `ν`. -/
def weightedWithMeasures {M G : Type*}
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure M) [μ.IsHaarMeasure] (ν : Measure G) [ν.IsHaarMeasure]
    (I : Dist A →ₗ[ℂ] Dist B) :
    Dist A ⊗[ℂ] HaarLine.DualMes M →ₗ[ℂ] Module.Dual ℂ (B.Q ⊗[ℂ] HaarLine.Mes G) :=
  (HaarLine.testCoord ν B.Q).toLinearMap.dualMap.comp
    (I.comp (HaarLine.distCoord μ (Dist A)).toLinearMap)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.stableWeighted
#check Langlands.Stabilization.Local.Weighted.endoscopicWeightedGerm
#check Langlands.Stabilization.Local.Weighted.weightedWithMeasures
