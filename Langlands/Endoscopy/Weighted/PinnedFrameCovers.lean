import Langlands.Endoscopy.Weighted.PinnedFrameAlignment
import Langlands.Endoscopy.Weighted.FrameCoverClasses

/-! # Common covering representatives at all surviving twists -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open RationalLie MulAction TwistedConjugacy

private theorem lift_representatives {F : Type} [Field F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    {m : H ⟶ G} {B : FrameLeviCover m} {x : Space H} (S : B.Shift x)
    (K : Type) [Field K] [Algebra F K] [IsAlgClosure F K]
    {I : Type} {X : I → Space H}
    (h : LieOrbitRepresentatives (rationalPoints H) {v | LieConjugateOver K x v} X)
    (Y : I → Space B.P) (he : ∀ q, S.shift (Y q) = X q) :
    letI := B.action
    LieOrbitRepresentatives (rationalPoints H) {v | LieConjugateOver K S.w v} Y := by
  let _ := B.action
  refine ⟨?_, ?_, ?_⟩
  · intro q
    obtain ⟨u, hu, hu'⟩ := (S.stable K).surjOn (h.mem q)
    exact S.injective (hu'.trans (he q).symm) ▸ hu
  · intro v hv
    obtain ⟨q, g, hg⟩ := h.covers _ ((S.stable K).mapsTo hv)
    refine ⟨q, g, S.injective ?_⟩
    rw [S.equivariant, he]
    exact hg
  · rintro q q' ⟨g, hg⟩
    apply h.separates
    refine ⟨g, ?_⟩
    dsimp only at hg ⊢
    rw [← he q, ← S.equivariant, hg, he]

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget.CompactFamily
open Langlands.Geometry.Building TwistedConjugacy DiagramTwistedPointProof
open DiagramFrame.Logarithm.Parameter.Family

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {I : DiagramJordan D (W.point (P.L.q j.val))}
  {x : C.O.diagramLocus (W.point (P.L.q j.val))} {Q : DiagramFrame D}
  {K : W.CompactFamily j hp I x Q} {i : {k // K.pairs.survives k}}
  (R : K.Descent i)
set_option synthInstance.maxHeartbeats 230000
local notation "Ω" => SeparableClosure F
local notation "M₁" => R.placement.lower
local notation "H₁" => R.common.source.twist.D
local instance affSource : IsAffineHom (H₁).X.hom := R.common.source.red.isAffineHom
local instance smSource : Smooth (H₁).X.hom := R.common.source.red.smooth

namespace Descent
/-- Make one choice of the smaller covering Levi and of the shift over the
reference survivor. At each survivor realize that same group and map inside
the ambient cover, together with the larger covering Levi. -/
structure Covers where
  attached : ∀ k, Attached R.common k
  base : (M₁).Refinement ((M₁).f ≫ (attached i).large)
  realization : ∀ k, base.lift.Realization ((M₁).f ≫ (attached k).large)
  outer : ∀ k, (realization k).cover.Outer

theorem exists_covers : Nonempty R.Covers := by
  let N := fun k => Classical.choice (exists_attached R.common k)
  obtain ⟨B⟩ := R.exists_refinement (N i)
  let C := fun k => Classical.choice (R.common_cover (N i) (N k) B)
  have h (k) : Nonempty (C k).cover.Outer := by
    obtain ⟨_, _, hz, hj⟩ := (N k).large_levi
    exact (C k).cover.exists_outer hz hj
  exact ⟨⟨N, B, C, fun k => Classical.choice (h k)⟩⟩

namespace Covers
variable {R} (B : R.Covers) (k : {y // K.pairs.survives y})
local notation "Wₖ" => R.common.model k
local instance affTarget : IsAffineHom (Wₖ).H.X.hom :=
  (IsConnectedReductive.of_iso (Wₖ).q.symm R.common.source.red).isAffineHom
local notation "S₀" => B.base.lift
local notation "Sₖ" => FrameLeviCover.Shift.Realization.lift (B.realization k)
local notation "Dₖ" => B.outer k
local notation "Lₖ" => FrameLeviCover.Outer.lift (B.outer k) (Sₖ)

def lower : (M₁).Refinement ((M₁).f ≫ (B.attached k).large) :=
  ⟨(B.realization k).cover, (Sₖ)⟩

/-- The domain of (4) is independent of the survivor. -/
def classes : (S₀).Classes Ω ≃ (Lₖ).Classes Ω :=
  (B.lower k).inclusionEquiv (Dₖ)

theorem classes_apply (u : (S₀).Points Ω) :
    B.classes k ((S₀).classOf Ω u) = (Lₖ).classOf Ω ((Dₖ).includePoint (Sₖ) Ω u) :=
  (B.lower k).inclusionEquiv_apply (Dₖ) u

/-- The larger ordinary classes are represented by the included vectors
from the one reference refinement. -/
theorem representatives : letI := (Dₖ).cover.action
    LieOrbitRepresentatives (rationalPoints (H₁)) {v | LieConjugateOver Ω (Lₖ).w v}
      (fun q => (Lie.targetMapLinear (Dₖ).t F (B.base.vector q) : Space (Dₖ).cover.P)) := by
  have h := DiagramFrame.Logarithm.Parameter.Family.Restriction.Refinement.large_reps (U := (M₁))
  refine lift_representatives (Lₖ) Ω h (fun q => Lie.targetMapLinear (Dₖ).t F (B.base.vector q)) ?_
  intro q
  rw [(Dₖ).shift, (B.realization k).shift_eq, B.base.shift_vector]

/-- In each integral target the included, shifted inverse-transporter
point has the original matching label. -/
theorem target_label (c : B.base.Index) :
    Lie.targetMapLinear (Wₖ).q.hom F
      ((Lₖ).shift (Lie.targetMapLinear (Dₖ).t F (B.base.point c))) ∈
        orbit (rationalPoints (Wₖ).H) (R.common.targetRep k ((M₁).equiv c.1)) := by
  rw [(Dₖ).shift]
  exact R.target_label (B.attached k) (B.lower k) c

end Covers
end Descent
end PinnedLevi.GeometricTarget.CompactFamily
end Langlands.Endoscopy.Weighted.Unramified
