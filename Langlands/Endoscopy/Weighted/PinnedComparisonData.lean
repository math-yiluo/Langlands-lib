import Langlands.Endoscopy.Weighted.PinnedCoverNormalization
import Langlands.Endoscopy.Weighted.MatchedDualCoordinates

/-! # Comparison in common root and geometric torus coordinates -/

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

namespace CentralizerArrangement.CoverCells.Heights.Measures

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

/-- A geometric identification of the common covering Levi, with matched
    expansions in dual torus coordinates at each twist. -/
structure PinnedComparisonData (S : SurvivingClasses Q q J) (B₀ : Alignment X₀ (Q := Q) (J := J))
    (Δ : PinnedLieTarget M₀ Y₀ T₀) where
  iso : Cv.leviSc ≅ M₀.group
  group : ∀ y, (B₀.R y).S ≃* rationalPoints Cv.leviSc
  action : ∀ y (g : (B₀.R y).S) v, B₀.incl y ((B₀.R y).π g • v) = group y g • B₀.incl y v
  matched : ∀ y, MatchedExpansion S y (B₀.R y) (B₀.levi y)
  transport : ∀ y, LieOrbitFactor.Transport (matched y).E.orbit Δ.orbit
  coords : ∀ y, (matched y).DualCoordinates Δ (transport y)
  compatible : ∀ y v, (extend (SeparableClosure F) M₀.group
    (Lie.targetMapLieHom iso.hom F (B₀.incl y v))).val = (transport y).point ((matched y).f v)
  restriction : B₀.ω.comp Q.M.subtype = Q.L.ω
  neutral : Q.L.NeutralConjugacy
  roots : ∀ y, Δ.CommonMatch (matched y).R
  pin : ∀ y, LieSplitting.PinningChange (matched y).E.p Δ.Z.splitting (transport y)

namespace PinnedComparisonData

variable (B₂ : PinnedComparisonData S B₀ Δ)

/-- Read the character transport from the torus morphism by dual restriction. -/
def alignment : PinnedAlignment S B₀ Δ where
  iso := B₂.iso
  group := B₂.group
  action := B₂.action
  matched := B₂.matched
  transport := B₂.transport
  character y := (B₂.coords y).transport
  compatible := B₂.compatible
  restriction := B₂.restriction
  neutral := B₂.neutral

theorem scalar (y : Fin n) : B₂.alignment.aligned.κ y = (B₂.matched y).scalar := by
  have he := (B₂.roots y).base_eq (B₂.matched y).E (B₂.transport y)
    (B₂.coords y).pulls (B₂.pin y)
  change (B₂.matched y).scalar * (B₂.matched y).E.orbit.base / Δ.orbit.base = _
  rw [he, mul_div_cancel_right]

/-- Membership in the two cosets for the extensions to the twisted spaces. -/
structure UnitCosets (y : Fin n) : Prop where
  target : Q.L.q q.val ∈ (Q.L.U.target.extension (B₂.matched y).o').coset
  source : Q.L.P.left (B₂.matched y).e₀ (B₂.matched y).η₀ ∈
    (Q.L.U.source.extension (B₂.matched y).o).coset

theorem relative (y : Fin n) (h : B₂.UnitCosets y) :
    (B₂.alignment.aligned.κ y : ℂ) = (B₂.matched y).E.relative :=
  PinnedAlignment.CommonPinning.relative (R := B₂.alignment) (y := y)
    ⟨B₂.roots y, B₂.pin y, h.target, h.source⟩

variable [∀ y, Fintype (J y)] {B₁ : ∀ y x, ClassChart B₀ y x}
  (I : B₂.alignment.IntegralFamily B₁ Z)

/-- The point of the integral, the factor and the original class all
    use the same transporter. No unit coset hypothesis is needed. -/
theorem compare (y : Fin n) (x : J y) (c : (B₀.R y).orbit x) (t : A.faceIndices) :
    let a := scOrbitTransporter (B₀.R y).π ((B₀.R y).X x) c
    let Y := B₂.alignment.vector (B₀.incl y (a⁻¹ • (B₀.R y).pr ((B₀.R y).X x)))
    let k := B₀.index y ⟨x,c⟩
    X₀.image k = I.p (((B₁ y x).r a)⁻¹ • (B₁ y x).Y) ∧
    (B₂.alignment.comparison I.data).read t
      (((I.data.family (fun _ => B₂.alignment.factor)).W t).D.point k) = Y ∧
    (B₀.ω (S.g ⟨y,x⟩) : ℂ) * (Q.sums q).factor (S.label ⟨y,x⟩) *
      (B₀.ω ((B₀.R y).incl a) : ℂ) =
      ((B₂.matched y).scalar : ℂ) * Δ.orbit.rationalFactor Y := by
  have hh := I.at_representative y x c t
  rw [B₂.scalar] at hh
  exact hh

theorem coefficient (y : Fin n) (c : X₀.I) (t : A.faceIndices) (h : B₂.UnitCosets y) :
    B₂.alignment.coefficient I.data y c = (B₂.matched y).E.relative * Δ.orbit.rationalFactor
      ((B₂.alignment.comparison I.data).read t
        (((I.data.family (fun _ => B₂.alignment.factor)).W t).D.point c)) := by
  rw [PinnedAlignment.read_point, PinnedAlignment.coefficient_eq, B₂.relative y h]
  rfl

end PinnedComparisonData
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
