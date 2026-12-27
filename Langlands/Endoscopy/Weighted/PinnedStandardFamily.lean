import Langlands.Endoscopy.Weighted.PinnedTwistAverage
import Langlands.Endoscopy.Weighted.AuxiliaryCover

/-! # Standard barred expansions for the original and auxiliary transfers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open scoped NNReal

namespace Unramified
open ActionOrbital CharZeroLocalField CentralizerArrangement.CoverCells.Heights
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u l z a' b' i' j' k' t
variable {E₀ : Type} [Field E₀] [ValuativeRel E₀] {U₀ : ModelField E₀} [CharZero U₀.F]
  {p : ℕ} {Q : InducedRegular.{a,b,d,0,w',0} U₀.F} {q : Q.L.rows.regular}
  {C : CompactLieData.{0,u,l,z,a',b',i',j',k'} U₀ p}

/-- One pinned realization of the contributing twists, with the
standard compact convention on the barred Lie rows. -/
structure PinnedStandardFamily (Q : InducedRegular.{a,b,d,0,w',0} U₀.F) (q : Q.L.rows.regular)
    (C : CompactLieData.{0,u,l,z,a',b',i',j',k'} U₀ p) where
  D : DiagramReference U₀.F
  G : GroupScheme (Spec (CommRingCat.of U₀.F))
  [affG : IsAffineHom G.X.hom]
  X : Type v
  B : TwistedSpace (rationalPoints G) X
  U : TwistedUnit B
  m : D.G ⟶ G
  V : TwistedUnit Q.R.space
  T : TwistedLeviModel B U m
  E : TwistChart U V
  I : PinnedLevi T E
  K : PinnedField T
  W : AmbientIntegrals T E
  neutral : Q.L.NeutralConjugacy
  n : ℕ
  J : Type s
  [classes : Fintype J]
  S : SurvivingClasses Q q (fun _ : Fin n => J)
  position : ∀ y, PinnedLevi.ExponentialPosition I K S y
  transfer : ∀ y, (position y).Transfer
  faces : ∀ y, (transfer y).BarredFaces W C
  charts : ∀ y, (faces y).StandardCharts neutral

namespace PinnedStandardFamily
attribute [instance] affG classes
variable (A : PinnedStandardFamily.{v,w',a,b,d,s,u,l,z,a',b',i',j',k'} Q q C)

def ratio (y : Fin A.n) : ℝ≥0 := (A.position y).twistRatio A.W

theorem ratio_pos (y : Fin A.n) : 0 < A.ratio y :=
  (A.transfer y).twistRatio_pos A.W A.neutral

/-- Scalar converting the standard barred sum into the transferred
group sum. -/
def coefficient : ℂ := (A.n : ℂ)⁻¹ * ∑ y, (A.ratio y : ℂ)⁻¹

theorem transferred : (Q.sums q).transferred = A.coefficient * C.ordinary :=
  PinnedLevi.ExponentialPosition.Transfer.transferred_standard A.W A.neutral C
    A.position A.transfer A.faces A.charts

theorem coefficient_of_constant (r : ℝ≥0) (h : ∀ y, A.ratio y = r) :
    A.coefficient = (r : ℂ)⁻¹ := by
  have hn : (A.n : ℂ) ≠ 0 := by exact_mod_cast A.S.pos.ne'
  simp only [coefficient, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hn _

end PinnedStandardFamily

namespace AuxiliaryArgument
variable {P : InducedRegular.{a,b,d,0,w',0} U₀.F} {j : P.L.rows.regular} {r : P.Y}

/-- Identify the finite matching row at the central translate detected
by height. The character occurs on the coefficients prior to applying
the ordinary weighted distribution. -/
structure StandardLift (A : AuxiliaryArgument.{w',a,b,d,t} P j r)
    (C : CompactLieData.{0,u,l,z,a',b',i',j',k'} U₀ p) where
  c : (P.aux r).C
  height : A.rows.height.UnitFiber j.val c
  Q : InducedRegular.{a,b,d,0,w',0} U₀.F
  q : Q.L.rows.regular
  coeff : (⟨(P.aux r).aux, (P.aux r).ordinary, A.rows.translatedRow A.index c⟩ :
      Σ B : Tests.{a,b}, Ordinary B × (B.Index →₀ ℂ)) =
    ⟨Q.A, Q.R, (↑((P.aux r).χ c) : ℂ) • Q.L.rows.coeff q⟩
  family : PinnedStandardFamily.{v,w',a,b,d,s,u,l,z,a',b',i',j',k'} Q q C

namespace StandardLift
variable {A : AuxiliaryArgument.{w',a,b,d,t} P j r}
  (L : StandardLift.{v,w',a,b,d,s,u,l,z,a',b',i',j',k',t} A C)

theorem raw_transfer : P.raw j r = (L.Q.sums L.q).transferred := by
  have hp := P.comparison unitEvaluation.2.2 movingOrder
  have hq := L.Q.comparison unitEvaluation.2.2 movingOrder
  have hd : (P.aux r).DisjointCells {L.c} := by
    intro x hx y hy hxy
    exact (hxy ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim
  rw [InducedRegular.raw_average hp j r, centralSum _ _ _ hd _ L.height.resolves,
    Finset.sum_singleton]
  exact (A.rows.liftAt A.index L.c hq L.coeff).eval hq

theorem raw : P.raw j r = L.family.coefficient * C.ordinary :=
  L.raw_transfer.trans L.family.transferred

end StandardLift
end AuxiliaryArgument
end Unramified
end Langlands.Endoscopy.Weighted
