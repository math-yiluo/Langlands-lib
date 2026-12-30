import Langlands.Endoscopy.Weighted.PinnedArithmeticTransfer
import Langlands.Endoscopy.Weighted.PinnedFullRamification
import Langlands.Endoscopy.Weighted.GeometricTwistCentralizerProof

/-! # Transfer for contributing diagrams and the ramified transformation -/


noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w' a b d s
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
open DiagramUnramifiedCharts GaloisPointComparison TwistedConjugacy
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxRecDepth 4096
set_option maxHeartbeats 4200000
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
  {n : ℕ} {J : Type s} {q : Q.L.rows.regular}
  (I : PinnedLevi T E) (K : PinnedField T) (S : SurvivingClasses Q q (fun _ : Fin n => J)) (y : Fin n)

open Nonstandard GeometricLie StableOrbit LocalDuality LieOrbitFactor
open scoped GeometricLie
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

variable {I K S y} {C : Correction K}
open MatchingFibresCount
namespace GeometricTarget
variable (Z : GeometricTarget I C) (hp : D.HasPinning) (row : Z.Row q)
  (S : SurvivingClasses Q q (fun _ : Fin n => J))
local notation "Δ" => C.O.diagramLocus (Z.point (Q.L.q q.val))

/-- A contributing conjugacy class, tested on the ambient twisted coset. -/
def Contributes (δ : Δ) : Prop :=
  ∃ t, Q.R.space.conj t (Q.L.incl (Z.leviPoint q hp δ)) ∈ Q.R.coset

include row in
/-- A contributing point can be moved to a surviving source with no
choice of a Jordan position for the target. -/
theorem exists_source {δ : Δ} (hc : Z.Contributes hp δ) :
    ∃ v a, Q.L.P.conj a (Z.leviPoint q hp δ) = S.source v := by
  obtain ⟨t,ht⟩ := hc
  let r := Z.diagramLabel q hp row δ
  have h : Q.R.space.IsConjugate Q.M ((Q.sums q).δ r) (Q.L.incl (Z.leviPoint q hp δ)) :=
    Z.diagramLabel_spec q hp row δ
  have hh : ∃ v, S.label v = r := by
    by_contra! hmiss
    obtain ⟨g,_,hg⟩ := h
    exact S.misses r hmiss (g * t) (by rw [Q.R.space.conj_mul,hg]; exact ht)
  obtain ⟨v,hv⟩ := hh
  have h' : Q.R.space.IsConjugate Q.M ((Q.sums q).δ r) (S.ϕ v) :=
    ⟨S.g v,S.mem v,by rw [← hv]; exact S.move v⟩
  obtain ⟨a,ha,he⟩ := isConjugate_trans _ (isConjugate_symm _ h) h'
  exact ⟨v,⟨a,ha⟩,Q.L.injective ((Q.L.conj ⟨a,ha⟩ _).trans (he.trans (S.incl_source v).symm))⟩

include row in
theorem to_source (hn : Q.L.NeutralConjugacy) (δ : Δ) (v : Σ _ : Fin n, J) (a : Q.M)
    (ha : Q.L.P.conj a (Z.leviPoint q hp δ) = S.source v) :
    Z.absoluteFactor q hp δ * (Q.L.ω a : ℂ) = S.sourceFactor v := by
  obtain ⟨k,hk⟩ := row.test _ (Z.leviPoint_spec q hp δ).2
  dsimp only [absoluteFactor,SurvivingClasses.sourceFactor]
  rw [← ha,Q.L.U.conjugate,hn k _ _ hk,geometricTwist_centralizer_conj,
    Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj a⁻¹).injective]
  ring

variable [Fintype J] (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)
  (A : ExponentialPosition I K S y) (R : A.FullTransfer)

/-- Keep the right conjugation from the given diagram to the surviving
source before the transporter of the refined representative. -/
def weighted (δ : Δ) (a : Q.M) (c : A.shifted.Index) : ℂ :=
  Z.absoluteFactor q hp δ * (W.ω (a.val * A.shifted.R.transporter c.1 c.2) : ℂ)

include row hn in
theorem weighted_eq (δ : Δ) (a : Q.M) (c : A.shifted.Index)
    (ha : Q.L.P.conj a (Z.leviPoint q hp δ) = S.source ⟨y,c.1⟩) :
    Z.weighted hp S W A δ a c = A.shifted.groupTerm c := by
  rw [weighted,map_mul,Units.val_mul,← mul_assoc,A.shifted.groupTerm_eq W.ω W.character.restrict]
  have h : W.ω a.val = Q.L.ω a := DFunLike.congr_fun W.character.restrict a
  rw [h,Z.to_source hp row S hn δ _ a ha]

include row hn in
theorem compare (δ : Δ) (a : Q.M) (c : A.shifted.Index)
    (ha : Q.L.P.conj a (Z.leviPoint q hp δ) = S.source ⟨y,c.1⟩) :
    Z.weighted hp S W A δ a c = (R.multiplier : ℂ) * R.factor c ∧
      (R.presentation W hn).X₀.point c = A.action.embed (A.shifted.point c) :=
  ⟨(Z.weighted_eq hp row S W hn A δ a c ha).trans (R.groupTerm c),(R.same_point W hn c).1⟩

include row hn in
theorem all_contributing (A₁ : ∀ y, ExponentialPosition I K S y) (R₁ : ∀ y, (A₁ y).FullTransfer)
    (δ : Δ) (hc : Z.Contributes hp δ) :
    ∃ (y : Fin n) (x : J) (a : Q.M), Q.L.P.conj a (Z.leviPoint q hp δ) = S.source ⟨y,x⟩ ∧
      ∀ c : (A₁ y).shifted.R.orbit x,
        Z.weighted hp S W (A₁ y) δ a ⟨x,c⟩ = ((R₁ y).multiplier : ℂ) * (R₁ y).factor ⟨x,c⟩ ∧
        ((R₁ y).presentation W hn).X₀.point ⟨x,c⟩ = (A₁ y).action.embed ((A₁ y).shifted.point ⟨x,c⟩) := by
  obtain ⟨⟨y,x⟩,a,ha⟩ := Z.exists_source hp row S hc
  exact ⟨y,x,a,ha,fun c => Z.compare hp row S W hn (A₁ y) (R₁ y) δ a ⟨x,c⟩ ha⟩

include row hn in
/-- Simultaneous character transformation with independently chosen
representatives of the source classes before and after permutation. -/
theorem ramified {j₀ : DiagramJordan D (Z.point (Q.L.q q.val))} (norms : D.HasRootNorms)
    (ht : PinnedTorsionCoordinatesStatement) (f : RegularDiagramFibre C.O (Z.point (Q.L.q q.val)))
    (B₁ : Z.JordanPinning q j₀ A.shift.m) (hz : IsEmpty (Z.PositionedDiagram q j₀))
    (hs : A.shift.n.UnramifiedTorus) (hm : R.chart.target.NeutralRoots) :
    R.chart.multiplier A.V₁ R.integral ≠ 1 ∧
    ∀ z : A.N.integralPoints A.H₁, ∃ e : Equiv.Perm A.shifted.Index, ∀ c,
      z.val • A.V₁.differential (A.shifted.point c) ∈
        orbit A.V₁.rationalImage (A.V₁.differential (A.shifted.point (e c))) ∧
      R.factor (e c) = (R.chart.multiplier A.V₁ R.integral z : ℂ) * R.factor c ∧
      ∀ (δ δ' : Δ) (a a' : Q.M),
        Q.L.P.conj a (Z.leviPoint q hp δ) = S.source ⟨y,c.1⟩ →
        Q.L.P.conj a' (Z.leviPoint q hp δ') = S.source ⟨y,(e c).1⟩ →
        Z.weighted hp S W A δ' a' (e c) = (R.chart.multiplier A.V₁ R.integral z : ℂ) *
          Z.weighted hp S W A δ a c := by
  have hr := Z.ramified_of_no_position q hp norms ht f B₁ hz
  refine ⟨R.nontrivial B₁.chamber hs hr hm,fun z => ?_⟩
  obtain ⟨e,he⟩ := R.permutes W hn z
  refine ⟨e,fun c => ⟨(he c).1,(he c).2.1,?_⟩⟩
  intro δ δ' a a' ha ha'
  rw [Z.weighted_eq hp row S W hn A δ' a' (e c) ha',Z.weighted_eq hp row S W hn A δ a c ha]
  exact (he c).2.2

end GeometricTarget

namespace HyperspecialRow
variable (H : HyperspecialRow I K q) (S : SurvivingClasses Q q (fun _ : Fin n => J))
  [Fintype J] (W : AmbientIntegrals T E) (hn : Q.L.NeutralConjugacy)

include hn in
theorem all_normalized (row : H.target.Row q)
    (A₁ : ∀ y, ExponentialPosition I K S y) (R₁ : ∀ y, (A₁ y).FullTransfer)
    (N : ∀ y, (R₁ y).ArithmeticReduction) (r : ∀ y, (N y).Calibrated)
    (δ : H.correction.O.diagramLocus (H.target.point (Q.L.q q.val)))
    (hc : H.target.Contributes H.pin δ) :
    ∃ (y : Fin n) (x : J) (a : Q.M), Q.L.P.conj a (H.target.leviPoint q H.pin δ) = S.source ⟨y,x⟩ ∧
      ∀ c : (A₁ y).shifted.R.orbit x,
        H.target.weighted H.pin S W (A₁ y) δ a ⟨x,c⟩ =
          (R₁ y).chart.target.orbit.rationalFactor ((A₁ y).shifted.point ⟨x,c⟩) ∧
        ((R₁ y).presentation W hn).X₀.point ⟨x,c⟩ = (A₁ y).action.embed ((A₁ y).shifted.point ⟨x,c⟩) := by
  obtain ⟨y,x,a,ha,h⟩ := H.target.all_contributing H.pin row S W hn A₁ R₁ δ hc
  refine ⟨y,x,a,ha,fun c => ⟨?_,(h c).2⟩⟩
  rw [(h c).1,(r y).one H,Units.val_one,one_mul]
  rfl

end HyperspecialRow
end PinnedLevi
end Unramified
end Langlands.Endoscopy.Weighted
