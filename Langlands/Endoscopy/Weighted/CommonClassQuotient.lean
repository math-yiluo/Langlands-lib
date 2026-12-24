import Langlands.Endoscopy.Weighted.DiagramClassQuotient
import Langlands.Endoscopy.Weighted.CommonRefinement

/-! # Ordinary and refined classes of the common integral twists -/


noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 1200000

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

/-- Formula (4) at the Levi face common to the surviving twists. -/
def classEquiv :
    D₀.shift.small.rationalClasses B₀.parameter.q.1 ≃ S.rationalClasses B₀.parameter.q.1 :=
  D₀.shift.classEquiv D₀.identifies

namespace Refined

variable {D₀} (J : D₀.Refined)

theorem ordinary_reps : LieOrbitRepresentatives (rationalPoints D₀.lower.group)
    (show Set D₀.lower.lie from J.toShift.shifted.locus)
    (lieClassPoint Ω D₀.lower.group D₀.x) :=
  (J.refinement ⟨0, D₀.family.classes.pos⟩).reps

/-- Undo the central translation on each representative already used for
the integral Jordan family. -/
def ordinaryPoint (q : D₀.Classes) : D₀.face.small.classOf B₀.parameter.q.1 :=
  ⟨J.projection.pr (lieClassPoint Ω D₀.lower.group D₀.x q), by
    rw [J.toShift.stable_eq, ← J.projection.image_eq]
    exact ⟨_, J.ordinary_reps.mem q, rfl⟩⟩

theorem shift_ordinaryPoint (q : D₀.Classes) :
    D₀.shift.small.shift J.Z₀ (J.ordinaryPoint q).val =
      lieClassPoint Ω D₀.lower.group D₀.x q :=
  J.projection.right _ (J.ordinary_reps.mem q)

/-- Identify the common ordinary labels with the smaller quotient in (4). -/
def ordinaryEquiv : D₀.Classes ≃ D₀.shift.small.rationalClasses B₀.parameter.q.1 := by
  refine Equiv.ofBijective (fun q =>
    D₀.shift.small.rationalClass B₀.parameter.q.1 (J.ordinaryPoint q)) ⟨?_, ?_⟩
  · intro i j hij
    apply J.ordinary_reps.separates
    obtain ⟨k, hk⟩ := (D₀.shift.small.rationalClass_shift_iff J.transports
      (J.ordinaryPoint i) (J.ordinaryPoint j)).mp hij
    rw [J.shift_ordinaryPoint, J.shift_ordinaryPoint] at hk
    exact ⟨k, hk⟩
  · intro c
    induction c using Quotient.inductionOn with
    | _ y =>
      have hy : D₀.shift.small.shift J.Z₀ y.val ∈ J.toShift.shifted.locus :=
        J.toShift.shifted.shift_bij.mapsTo (J.toShift.stable_eq ▸ y.property)
      obtain ⟨q, k, hk⟩ := J.ordinary_reps.covers _ hy
      refine ⟨q, (D₀.shift.small.rationalClass_shift_iff J.transports
        (J.ordinaryPoint q) y).mpr ⟨k, ?_⟩⟩
      rw [J.shift_ordinaryPoint]
      exact hk

/-- The same labels index the larger quotient, without any permutation. -/
def largerEquiv : D₀.Classes ≃ S.rationalClasses B₀.parameter.q.1 :=
  J.ordinaryEquiv.trans D₀.classEquiv

theorem largerEquiv_apply (q : D₀.Classes) :
    J.largerEquiv q = S.rationalClass B₀.parameter.q.1
      (D₀.shift.includePoint D₀.identifies (J.ordinaryPoint q)) := rfl

/-- A refined index still lies over its original ordinary label. The
transporter in (5) and (6) acts by its inverse on the left. -/
theorem ordinaryEquiv_point (c : J.Index) :
    J.ordinaryEquiv c.1 = D₀.shift.small.rationalClass B₀.parameter.q.1
      ⟨J.point c, J.reps.mem c⟩ := by
  apply (D₀.shift.small.rationalClass_shift_iff J.transports (J.ordinaryPoint c.1)
    ⟨J.point c, J.reps.mem c⟩).mpr
  erw [J.shift_ordinaryPoint c.1]
  exact ⟨_, (J.projection.shift_pointAt J.toShift.base_eq c).symm⟩

theorem largerEquiv_point (c : J.Index) :
    J.largerEquiv c.1 = S.rationalClass B₀.parameter.q.1
      (D₀.shift.includePoint D₀.identifies ⟨J.point c, J.reps.mem c⟩) :=
  congrArg D₀.classEquiv (J.ordinaryEquiv_point c)

private def sigmaFibre {ι₀ : Type} {α : ι₀ → Type} (q : ι₀) :
    {c : Σ i, α i // c.1 = q} ≃ α q where
  toFun := fun ⟨⟨i, z⟩, hi⟩ => (show i = q from hi) ▸ z
  invFun := fun z => ⟨⟨q, z⟩, rfl⟩
  left_inv := by rintro ⟨⟨i, z⟩, rfl⟩; rfl
  right_inv := fun _ => rfl

/-- The fibre of the map from refined representatives to the larger
ordinary quotient is exactly the corresponding orbit index set. -/
def fibreEquiv (q : D₀.Classes) :
    {c : J.Index // S.rationalClass B₀.parameter.q.1
      (D₀.shift.includePoint D₀.identifies ⟨J.point c, J.reps.mem c⟩) = J.largerEquiv q} ≃
    SCOrbitIndex (rationalPoints.map D₀.shift.small.f)
      (lieClassPoint Ω D₀.lower.group D₀.x q) := by
  let h : ∀ c : J.Index, S.rationalClass B₀.parameter.q.1
      (D₀.shift.includePoint D₀.identifies ⟨J.point c, J.reps.mem c⟩) = J.largerEquiv q ↔
      c.1 = q := fun c => by
        rw [← J.largerEquiv_point]
        exact J.largerEquiv.injective.eq_iff
  let e : {c : J.Index // S.rationalClass B₀.parameter.q.1
      (D₀.shift.includePoint D₀.identifies ⟨J.point c, J.reps.mem c⟩) = J.largerEquiv q} ≃
      {c : J.Index // c.1 = q} := Equiv.subtypeEquiv (Equiv.refl J.Index) h
  exact e.trans (sigmaFibre (α := fun i => SCOrbitIndex (rationalPoints.map D₀.shift.small.f)
    (lieClassPoint Ω D₀.lower.group D₀.x i)) q)

open GeometricLie StableOrbit

/-- Extend a refined representative into the rational locus of the
geometric orbit of the chosen covering point. -/
def coverPoint (c : J.Index) :
    RationalPoint (Points Ω D₀.upper.group) (extend Ω D₀.upper.group J.X₀) :=
  ⟨(extend Ω D₀.upper.group (J.point c)).val,
    show J.point c ∈ rationalStableOrbit (extend Ω D₀.upper.group J.X₀) from
      J.toShift.stable_eq ▸ J.reps.mem c,
    (extend Ω D₀.upper.group (J.point c)).property⟩

/-- The refinement labels the rational classes for the covering group
itself, using the stable-orbit quotient based at the chosen lift. -/
def coverEquiv : J.Index ≃ lieClassIndices Ω D₀.upper.group J.X₀ := by
  have : IsAffine D₀.upper.group.X.left := isAffine_of_isAffineHom D₀.upper.group.X.hom
  have h := J.reps
  rw [J.toShift.stable_eq] at h
  have hr := extend_representatives h
  refine Equiv.ofBijective (fun c => Quotient.mk _ (J.coverPoint c)) ⟨?_, ?_⟩
  · exact fun i j hij => hr.separates i j (Quotient.exact hij.symm)
  · intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      obtain ⟨c, hc⟩ := hr.covers x.val x.property
      exact ⟨c, (Quotient.sound hc).symm⟩

theorem coverEquiv_apply (c : J.Index) :
    J.coverEquiv c = Quotient.mk _ (J.coverPoint c) := rfl

theorem card_cover :
    let _ : Finite D₀.Classes := D₀.family.finite
    let _ := Fintype.ofFinite D₀.Classes
    Nat.card (lieClassIndices Ω D₀.upper.group J.X₀) =
    ∑ q : D₀.Classes, Nat.card (SCOrbitIndex (rationalPoints.map D₀.shift.small.f)
      (lieClassPoint Ω D₀.lower.group D₀.x q)) := by
  intro _ _
  rw [← Nat.card_congr J.coverEquiv]
  let i : D₀.Twists := ⟨0, D₀.family.classes.pos⟩
  change Nat.card (Σ q, (J.refinement i).orbit q) =
    ∑ q : D₀.Classes, Nat.card ((J.refinement i).orbit q)
  rw [Nat.card_sigma]

end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
