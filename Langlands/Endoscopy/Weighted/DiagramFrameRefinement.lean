import Langlands.Endoscopy.Weighted.FrameCoverShift
import Langlands.Endoscopy.Weighted.DiagramFrameLevi
import Langlands.Endoscopy.Weighted.LeviCoverIndexProof
import Langlands.Endoscopy.Weighted.SimplyConnectedOrbitsProof

/-! # Covering orbit representatives with inverse transporters -/
noncomputable section
open CategoryTheory AlgebraicGeometry MulAction
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField TwistedConjugacy RationalLie
open Langlands.Endoscopy.Weighted.Unramified

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 230000

namespace DiagramFrame.Logarithm.Parameter.Family.Restriction
attribute [local instance] diagramTopology affineG
universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma} {L : P.Logarithm I} {A : L.Parameter O δ}
  {V : A.Family} {i : V.Y} {R : A.residual.twist.Rebase (V.t i)}
  (U : V.Restriction i R) {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
local notation "Ω" => SeparableClosure F

/-- Cover the smaller Levi in the ambient group and split off the
ambient central term at its given base vector. -/
structure Refinement (m : U.H ⟶ G) where
  cover : FrameLeviCover m
  lift : cover.Shift U.x

theorem exists_refinement (hG : IsConnectedReductive G) {m : U.H ⟶ G}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ G} (ha : IsSplitSubtorus a)
    (hm : (torusCentralizer a).IsRepresentedBy m) : Nonempty (U.Refinement m) := by
  obtain ⟨C⟩ := FrameLeviCover.exists_of_levi hG ha hm
  obtain ⟨S⟩ := C.exists_shift U.x
  exact ⟨⟨C, S⟩⟩

namespace Refinement
variable {U} {m : U.H ⟶ G} (E : U.Refinement m)
local notation "C₁" => E.cover
local notation "S₁" => E.lift
local notation "π₁" => rationalPoints.map E.cover.f
local notation "H₁" => rationalPoints U.H
local notation "P₁" => E.cover.P

local instance leviAction : MulAction (rationalPoints U.H) (Space E.cover.P) := E.cover.action

/-- The covering Lie vector attached to an ordinary rational class. -/
def vector (q : U.Classes) : Space (P₁) :=
  ((S₁).stable Ω |>.surjOn (U.small.mem q)).choose

theorem vector_mem (q : U.Classes) : LieConjugateOver Ω (S₁).w (E.vector q) :=
  ((S₁).stable Ω |>.surjOn (U.small.mem q)).choose_spec.1

theorem shift_vector (q : U.Classes) : (S₁).shift (E.vector q) = U.point q :=
  ((S₁).stable Ω |>.surjOn (U.small.mem q)).choose_spec.2

theorem ordinary : LieOrbitRepresentatives (H₁) {w | LieConjugateOver Ω (S₁).w w} E.vector := by
  refine ⟨E.vector_mem, ?_, ?_⟩
  · intro w hw
    obtain ⟨q, g, hg⟩ := U.small.covers _ (((S₁).stable Ω).mapsTo hw)
    refine ⟨q, g, (S₁).injective ?_⟩
    rw [(S₁).equivariant, E.shift_vector]
    exact hg
  · rintro q r ⟨g, hg⟩
    apply U.small.separates
    refine ⟨g, ?_⟩
    dsimp only at hg ⊢
    rw [← E.shift_vector q, ← (S₁).equivariant, hg, E.shift_vector]

theorem stable_smul (g : H₁) (w : Space (P₁)) (hw : LieConjugateOver Ω (S₁).w w) :
    LieConjugateOver Ω (S₁).w (g • w) := by
  obtain ⟨b, hb⟩ := ((S₁).stable Ω).mapsTo hw
  have hg : LieConjugateOver Ω U.x (g • (S₁).shift w) := by
    refine ⟨GaloisPoint.extend F Ω U.H (AffineWeil.sectionsCoeffEquiv F U.H g) * b, ?_⟩
    rw [map_mul, Module.End.mul_apply, hb]
    exact (GeometricLie.extend_smul Ω U.H g ((S₁).shift w)).symm
  obtain ⟨u, hu, he⟩ := ((S₁).stable Ω).surjOn hg
  rw [← (S₁).equivariant] at he
  exact (S₁).injective he ▸ hu

abbrev Fibre (q : U.Classes) := SCOrbitIndex (π₁) (E.vector q)
abbrev Index := Σ q, E.Fibre q

def transporter (q : U.Classes) (b : E.Fibre q) : H₁ := scOrbitTransporter (π₁) (E.vector q) b

def point (c : E.Index) : Space (P₁) := (E.transporter c.1 c.2)⁻¹ • E.vector c.1

theorem shift_point (c : E.Index) : (S₁).shift (E.point c) =
    (E.transporter c.1 c.2)⁻¹ • U.point c.1 := by
  rw [point, (S₁).equivariant, E.shift_vector]

/-- The point attached to a refinement stays over the same original
matching label. -/
theorem label (c : E.Index) : letI := R.red.isAffineHom
    Lie.targetMapLinear U.f F ((S₁).shift (E.point c)) ∈
      orbit (rationalPoints R.twist.D) (V.representative i R (U.equiv c.1)) := by
  have := R.red.isAffineHom
  obtain ⟨g, hg⟩ := (U.equiv_iff c.1 _).mp rfl
  refine ⟨rationalPoints.map U.f ((E.transporter c.1 c.2)⁻¹) * g, ?_⟩
  dsimp only at hg ⊢
  rw [mul_smul, hg, E.shift_point, GeometricLie.target_smul]

/-- Finiteness follows by adjoining the scheme centre to the rational
image of the cover. -/
theorem refined : Finite E.Index ∧ (∀ q, Function.Injective (E.transporter q)) ∧
    LieOrbitRepresentatives (rationalPoints (P₁)) {w | LieConjugateOver Ω (S₁).w w} E.point := by
  have hc : ∀ g ∈ schemeCenterPoints U.H, ∀ w : Space (P₁), g • w = w := by
    intro g hg w
    apply (C₁).injective F
    rw [(C₁).action_spec]
    exact LeviCoverIndexProof.adjoint_eq_self U.H g hg _
  have hf := LeviCoverIndexProof.finiteIndex (K := Ω) (C₁).cover (C₁).levi
    (C₁).square.commutes (C₁).square.represents.2
  obtain ⟨hr, ht, hfin⟩ := simplyConnectedOrbits (π₁) {w | LieConjugateOver Ω (S₁).w w}
    id E.vector E.stable_smul (fun _ _ => rfl) Function.injective_id.injOn E.ordinary
  rw [Set.image_id] at hr
  refine ⟨hfin _ hc hf inferInstance, ht, hr.mem, ?_, ?_⟩
  · intro w hw
    obtain ⟨c, ⟨_, s, rfl⟩, hs⟩ := hr.covers w hw
    exact ⟨c, s, ((C₁).action_cover s (E.point c)).symm.trans hs⟩
  · rintro c d ⟨s, hs⟩
    exact hr.separates c d ⟨⟨(π₁) s, s, rfl⟩, ((C₁).action_cover s (E.point c)).trans hs⟩

/-- The refined labels index the rational classes for the covering group itself. -/
def classEquiv : E.Index ≃ lieClassIndices Ω (P₁) (S₁).w :=
  E.refined.2.2.relabel (lieClassPoint_representatives Ω (P₁) (S₁).w)

theorem classEquiv_iff (c : E.Index) (q : lieClassIndices Ω (P₁) (S₁).w) :
    E.classEquiv c = q ↔ E.point c ∈ orbit (rationalPoints (P₁)) (lieClassPoint Ω (P₁) (S₁).w q) :=
  E.refined.2.2.relabel_iff (lieClassPoint_representatives Ω (P₁) (S₁).w) c q

end Refinement
end DiagramFrame.Logarithm.Parameter.Family.Restriction
end Langlands.Endoscopy.Weighted
