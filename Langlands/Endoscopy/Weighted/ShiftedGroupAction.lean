import Langlands.Endoscopy.Weighted.PinnedShiftedDescent
import Langlands.Endoscopy.Weighted.LeviCompactPermutation

/-! # Compact character on the shifted group coefficients of one twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s u l z a' b' i' j' k'

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace Unramified
open ActionOrbital CharZeroLocalField CentralizerArrangement.CoverCells.Heights
open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace PinnedLevi
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Q : InducedRegular.{a,b,d,0,w',0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
  {m : D.G ⟶ G} {V : TwistedUnit Q.R.space} {T : TwistedLeviModel B U m} {E : TwistChart U V}
  {n : ℕ} {J : Type s} [Fintype J] {q : Q.L.rows.regular}
  (I : PinnedLevi T E) (K : PinnedField T) (S : SurvivingClasses Q q (fun _ : Fin n => J)) (y : Fin n)

open Nonstandard GeometricLie StableOrbit LocalDuality

namespace ShiftedLevi
variable {I K S y} (A : ShiftedLevi I K S y)

/-- The group factor after the move to the actual source, weighted by the
transporter of the selected orbit representative in the fibre. -/
def groupTerm (c : A.Index) : ℂ :=
  S.sourceFactor ⟨y,c.1⟩ * (Q.L.ω (CoveringLevi.MatchedExpansion.leviTransporter
    (P := Q) (J := fun _ : Fin n => J) (y := y) (A := A.R) (h := A.levi) c.1 c.2) : ℂ)

omit [Fintype J] in
theorem groupTerm_eq (ω : Q.R.G →* ℂˣ) (hω : ω.comp Q.M.subtype = Q.L.ω) (c : A.Index) :
    A.groupTerm c = S.sourceFactor ⟨y,c.1⟩ * (ω (A.R.transporter c.1 c.2) : ℂ) := by
  have he := DFunLike.congr_fun hω (CoveringLevi.MatchedExpansion.leviTransporter
    (P := Q) (J := fun _ : Fin n => J) (y := y) (A := A.R) (h := A.levi) c.1 c.2)
  exact congrArg (fun z : ℂˣ => S.sourceFactor ⟨y,c.1⟩ * (z : ℂ)) he.symm

omit [Fintype J] in
theorem groupTerm_ne (c : A.Index) : A.groupTerm c ≠ 0 := by
  obtain ⟨k, hk⟩ := S.diagram_source ⟨y,c.1⟩
  rw [groupTerm, S.sourceFactor_eq _ k hk]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _))
    (Units.ne_zero _)) (Units.ne_zero _)

namespace Matched
variable {A} (U₁ : A.Matched)

omit [Fintype J] in
theorem groupTerm_factor (c : A.Index) : A.groupTerm c = (U₁.scalar : ℂ) * U₁.factor c :=
  U₁.expansion.compare_source U₁.transport U₁.character c.1 c.2 (A.point c) (U₁.points c)

omit [Fintype J] in
theorem factor_ne (c : A.Index) : U₁.factor c ≠ 0 := by
  have h := A.groupTerm_ne c
  rw [U₁.groupTerm_factor] at h
  exact right_ne_zero_of_mul h

include U₁ in
omit [Fintype J] in
/-- Membership comes from nonvanishing of the original group coefficient.
The central shift supplies coverage and the orbit refinement gives separation. -/
theorem point_representatives : LieOrbitRepresentatives (rationalPoints A.M.group)
    (rationalStableOrbit (GeometricLie.extend (SeparableClosure F) A.M.group A.Y)) A.point := by
  have hp := A.R.representatives A.upper A.read A.equivariantSC (Equiv.refl _) A.point (fun _ => rfl)
  refine ⟨?_, ?_, hp.separates⟩
  · intro c
    have hc := (U₁.chart.support (A.point c)).mp (U₁.factor_ne c)
    rw [A.M.stableToralClass_eq _ A.shift.origin] at hc
    exact hc
  · intro Y hY
    obtain ⟨z, hz, rfl⟩ := A.presentation.lift A.shift Y hY
    exact hp.covers _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩

/-- Character on the integral points of the ambient adjoint torus. -/
def characterOnUnits : A.N.integralPoints A.H₁ →* ℂˣ := U₁.chart.multiplier A.V₁ U₁.integral

omit [Fintype J] in
theorem nontrivial (hc : A.shift.m.RationalChamber) (hs : A.shift.n.UnramifiedTorus)
    (hr : ¬ A.shift.m.UnramifiedTorus) (hm : U₁.chart.target.NeutralRoots) :
    U₁.characterOnUnits ≠ 1 :=
  U₁.chart.detects A.V₁ U₁.integral hm ((U₁.chart.ramified_iff U₁.O).mp
    ((U₁.chart.barredInertia_iff U₁.O hc hs).mpr hr))

omit [Fintype J] in
/-- The same compact element acts on every refined representative, on both
sides of the factor comparison, and on the differential of the integral point. -/
theorem permutes (z : A.N.integralPoints A.H₁) :
    ∃ e : Equiv.Perm A.Index, ∀ c,
      z.val • A.V₁.differential (A.point c) ∈
        orbit A.V₁.rationalImage (A.V₁.differential (A.point (e c))) ∧
      U₁.factor (e c) = (U₁.characterOnUnits z : ℂ) * U₁.factor c ∧
      A.groupTerm (e c) = (U₁.characterOnUnits z : ℂ) * A.groupTerm c := by
  obtain ⟨e, he⟩ := U₁.chart.target.permutes A.V₁ U₁.integral U₁.face A.point
    U₁.point_representatives z
  refine ⟨e, fun c => ⟨(he c).1, (he c).2, ?_⟩⟩
  have hf : U₁.factor (e c) = (U₁.characterOnUnits z : ℂ) * U₁.factor c := (he c).2
  rw [U₁.groupTerm_factor, U₁.groupTerm_factor c, hf, mul_left_comm]

omit [Fintype J] in
theorem moves (z : A.N.integralPoints A.H₁) (hz : U₁.characterOnUnits z ≠ 1) :
    ∃ e : Equiv.Perm A.Index, ∀ c, e c ≠ c ∧
      z.val • A.V₁.differential (A.point c) ∈
        orbit A.V₁.rationalImage (A.V₁.differential (A.point (e c))) ∧
      U₁.factor (e c) = (U₁.characterOnUnits z : ℂ) * U₁.factor c ∧
      A.groupTerm (e c) = (U₁.characterOnUnits z : ℂ) * A.groupTerm c := by
  obtain ⟨e, he⟩ := U₁.permutes z
  refine ⟨e, fun c => ⟨fun h => ?_, he c⟩⟩
  have ht := (he c).2.2
  rw [h] at ht
  exact hz (Units.ext (mul_right_cancel₀ (A.groupTerm_ne c) (ht.symm.trans (one_mul _).symm)))

include U₁ in
/-- Cancellation before division by the fixed scalar of the twist. -/
theorem group_sum_zero (hc : A.shift.m.RationalChamber) (hs : A.shift.n.UnramifiedTorus)
    (hr : ¬ A.shift.m.UnramifiedTorus) (hm : U₁.chart.target.NeutralRoots) (w : A.Index → ℂ)
    (hw : ∀ (z : A.N.integralPoints A.H₁) c c', z.val • A.V₁.differential (A.point c) ∈
      orbit A.V₁.rationalImage (A.V₁.differential (A.point c')) → w c' = w c) :
    ∑ c, A.groupTerm c * w c = 0 := by
  obtain ⟨z, hz⟩ := DFunLike.ne_iff.mp (U₁.nontrivial hc hs hr hm)
  obtain ⟨e, he⟩ := U₁.permutes z
  let t := (U₁.characterOnUnits z : ℂ)
  have ht : t ≠ 1 := fun h => hz (Units.ext h)
  have hv : (∑ c, A.groupTerm c * w c) = t * ∑ c, A.groupTerm c * w c := by
    refine (Equiv.sum_comp e (fun c => A.groupTerm c * w c)).symm.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [(he c).2.2, hw z c _ (he c).1, mul_assoc]
  have hm : (t - 1) * (∑ c, A.groupTerm c * w c) = 0 := by
    rw [sub_mul, one_mul, ← hv, sub_self]
  exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr ht)

end Matched
end ShiftedLevi
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
