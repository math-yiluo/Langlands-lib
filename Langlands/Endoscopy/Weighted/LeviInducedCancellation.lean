import Langlands.Endoscopy.Weighted.DiagramInducedInertia
import Langlands.Endoscopy.Weighted.LeviWeightedCancellation

/-! # Cancellation for a shifted chart from the induced barred roots -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CoveringLevi

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open CentralizerArrangement CentralizerArrangement.CoverCells
open CentralizerArrangement.CoverCells.Heights CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{0,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,0,w',0} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J}
  {M₀ : DiagramPinned F (SeparableClosure F)} {Y₀ : Space M₀.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {Δ : PinnedLieTarget M₀ Y₀ T₀}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel
variable {A : CentralizerArrangement.{0,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000


open Nonstandard LocalDuality GaloisPointComparison LocalGalois LocalGalois.Separable

namespace PinnedAlignment.AdjointSquare

variable {N₀ : DiagramPinned F (SeparableClosure F)} {H₀ : LocalFieldIntegralModel F N₀.group}
  [IsAffine N₀.group.X.left] [IsAffineHom M.X.hom] [IsAffine M₀.group.X.left]
  [∀ y, Fintype (J y)] {B₁ : ∀ y x, ClassChart B₀ y x} (I : IntegralFamily S B₁ Z)

section Action

variable {R : PinnedAlignment S B₀ Δ} {U₀ : R.AdjointSquare D N₀ H₀}
  {O : LocalField.TopologicalData F Δ.L} {T₁ : LiePinnedIntegral O N₀ H₀}
  {g : N₀.integralPoints H₀} {e : Equiv.Perm X₀.I}

omit [IsAffineHom M.X.hom] [IsAffine M₀.group.X.left] in
/-- A detected transformation cancels the weighted sum even after
    multiplication by an invariant function of the rational index. -/
theorem Transformation.weighted_sum {I : IntegralFamily S B₁ Z}
    (tr : U₀.Transformation I T₁ g e) (hg : Δ.multiplier U₀.cover T₁ g ≠ 1)
    (w : X₀.I → ℂ) (hw : ∀ c, w (e c) = w c) :
    letI := Fintype.ofFinite X₀.I
    ∑ c, w c * (R.factor c * I.total c) = 0 := by
  let _ := Fintype.ofFinite X₀.I
  let f := fun c => w c * (R.factor c * I.total c)
  let z := (Δ.multiplier U₀.cover T₁ g : ℂ)
  have hz : z ≠ 1 := fun h => hg (Units.ext h)
  have hs : (∑ c, f c) = z * ∑ c, f c := by
    refine (Equiv.sum_comp e f).symm.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold f
    rw [hw, tr.lie, tr.weighted, mul_assoc, mul_left_comm]
  have he : (z - 1) * (∑ c, f c) = 0 := by rw [sub_mul, one_mul, ← hs, sub_self]
  exact (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hz)

end Action

variable {C₀ : ShiftedClass M₀ Y₀} {P₀ : C₀.PinnedChart T₀}
  {R : PinnedAlignment S B₀ P₀.target} (U₀ : R.AdjointSquare D N₀ H₀)
  {y : Fin n} (p : C₀.Presentation (B₀.R y) (fun z => R.vector (B₀.incl y z)))
  (hm : ∀ x, CompactUnit (B₁ y x).orbit.dh)
  (hroot : P₀.target.NeutralRoots)
  (hr : ∃ σ ∈ separableInertia F, (pinningStar C₀.h.pin σ).val ≠ 1)

/-- Vanishing of the common Lie sum, the individual twist contributions
    and, under the regular comparison, the transfer. -/
def Vanishes (R : PinnedAlignment S B₀ P₀.target) (I : IntegralFamily S B₁ Z) : Prop :=
  letI := Fintype.ofFinite X₀.I
  (∑ c, R.factor c * I.total c) = 0 ∧ (∀ y', S.contribution y' = 0) ∧
    (Q.Comparison → (Q.sums q).transferred = 0)

include p hm hroot hr in
/-- Use the barred star action and the shifted presentation of one twist
    to detect a compact point acting on every twist. -/
theorem detected {O : LocalField.TopologicalData F P₀.L} (T₁ : LiePinnedIntegral O N₀ H₀) :
    ∃ (g : N₀.integralPoints H₀) (e : Equiv.Perm X₀.I), P₀.multiplier U₀.cover T₁ g ≠ 1 ∧
      U₀.Transformation I T₁ g e ∧ ∀ c, e c ≠ c := by
  let b := PinnedAlignment.ofPinnedChart P₀ R y p
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp (P₀.detects U₀.cover T₁ hroot hr)
  obtain ⟨e, he⟩ := U₀.transforms I T₁ b hm g
  refine ⟨g, e, hg, he, fun c hc => ?_⟩
  have hχ := he.lie c
  rw [hc] at hχ
  exact hg (Units.ext (mul_right_cancel₀ (b.nonzero c) (hχ.symm.trans (one_mul _).symm)))

include U₀ p hm hroot hr in
theorem vanishes {O : LocalField.TopologicalData F P₀.L} (T₁ : LiePinnedIntegral O N₀ H₀) :
    Vanishes R I := by
  let _ := Fintype.ofFinite X₀.I
  obtain ⟨g, e, hg, he, _⟩ := U₀.detected I p hm hroot hr T₁
  have hz : (∑ c, R.factor c * I.total c) = 0 := by
    simpa only [one_mul] using he.weighted_sum hg (fun _ => 1) (fun _ => rfl)
  refine ⟨hz, fun y' => ?_, fun hq => ?_⟩
  · rw [I.sum_matched R, hz, mul_zero]
  · rw [I.transferred R hq, hz, mul_zero]

include U₀ p hm hroot hr in
/-- Construct the integral coordinates from a splitting stage of the
    actual pinned torus in the common adjoint quotient. -/
theorem vanishes_at_stage {M₁ : LiePinnedModel N₀ H₀} (B₃ : M₁.SplitStage)
    (field : B₃.field.toIntermediateField ≤
      (IsScalarTower.toAlgHom F P₀.L (SeparableClosure F)).fieldRange) : Vanishes R I := by
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let O := LocalField.canonicalTopologicalData F P₀.L (by
    intro x y
    rw [localNormedField_le, (ValuativeRel.valuation F).vle_iff_le])
  exact U₀.vanishes I p hm hroot hr (B₃.atStage O field)

end PinnedAlignment.AdjointSquare
end Langlands.Endoscopy.Weighted.CoveringLevi
