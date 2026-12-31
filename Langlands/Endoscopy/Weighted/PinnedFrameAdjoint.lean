import Langlands.Endoscopy.Weighted.FrameLevelAdjoint
import Langlands.Endoscopy.Weighted.PinnedFrameTorus

/-! # Adjoint squares of the common pinned shift -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
open RationalLie GeometricLie ActionOrbital CentralProjection
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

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
  {R : K.Descent i} (H : R.Covers)

namespace Attached
variable {S : Common K.realization i} (U₁ : K.pairs.Restriction i.val S.source)
  {b : Fin (Nat.card {k // K.pairs.survives k})} (N : Attached S (S.z b))


namespace FrameTorus
variable {U₁} (T₀ : FrameTorus U₁)

/-- Transport a reference torus to the given model, retaining its
integral group even when its distinguished torus is different. -/
def centralizerModel : CentralizerModel N.point := by
  let J₀ := S.model (S.z b)
  let t := T₀.t ≫ U₁.f ≫ J₀.q.hom
  have ht : IsMaximallySplitMaximalTorus t := by
    simpa only [Category.assoc] using T₀.maximal.comp_iso J₀.q
  have hD : IsConnectedReductive N.point.D :=
    IsConnectedReductive.of_iso N.models.model.model.genericIso.symm
      (N.models.model.reductive.isConnectedReductive_algebraMap F)
  have hJ : IsConnectedReductive J₀.H := IsConnectedReductive.of_iso J₀.q.symm S.source.red
  have hd : IsMaximallySplitMaximalTorus (t ≫ N.models.incl) := by
    obtain ⟨_, _, ha, hcent⟩ := N.models.centralizer
    exact isMaximallySplitMaximalTorus_comp_centralizer ha hcent hD hJ ht
  exact
    { torus := T₀.torus
      t := t ≫ N.models.incl
      maximal := hd
      tM := t ≫ J₀.j
      inLevi := by rw [Category.assoc t, N.models.square, Category.assoc t]
      model := N.models.model.model
      reductive := N.models.model.reductive
      level := N.models.model.level
      torusModel := T₀.model
      torusReductive := T₀.reductive
      torusIntegral := (Classical.choice (T₀.extends_twist (S.z b))).comp
        (Classical.choose N.models.levi.2.1) }

theorem torus_eq : (T₀.centralizerModel N).t = T₀.t ≫ U₁.f ≫ N.large := by
  change (T₀.t ≫ U₁.f ≫ (S.model (S.z b)).q.hom) ≫ N.models.incl = _
  simp only [large, Category.assoc]

theorem level (B : FrameLeviCover (U₁.f ≫ N.large)) :
    Nonempty (B.Level (T₀.centralizerModel N)) := by
  rw [B.level_iff, T₀.torus_eq N]
  refine ⟨⟨S.lowerMap U₁ (S.z b), ?_⟩, SubgroupFunctor.range_comp_le _ _⟩
  simp only [Common.lowerMap, large, Category.assoc, N.models.square]

end FrameTorus

variable {G₀ : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G₀.X.hom]
  {f₀ : U₁.H ⟶ G₀} (A₀ : U₁.Refinement f₀)

namespace PinnedShift
variable {U₁ A₀ N} (Z : PinnedShift U₁ A₀)

/-- The projection of the pinned torus lies in an integral reference torus. -/
def Integral : Prop := ∃ T₀ : FrameTorus U₁, ∃ t : Z.M.pin.torus.toGrp ⟶ T₀.torus.toGrp,
  Z.M.pin.inclusion ≫ Z.top.inv ≫ A₀.cover.f = t ≫ T₀.t

theorem integral_of_lower (T₀ : FrameTorus U₁) (t : Z.shift.n.pin.torus.toGrp ⟶ T₀.torus.toGrp)
    (ht : Z.shift.n.pin.inclusion ≫ Z.e.inv = t ≫ T₀.t) : Z.Integral := by
  obtain ⟨v, hv⟩ := Z.shift.D.torus.factors
  refine ⟨T₀, v ≫ t, ?_⟩
  rw [Z.inverse_projection, ← Category.assoc, ← hv, Category.assoc, ht, Category.assoc]

variable (Y₁ : A₀.lift.Realization (U₁.f ≫ N.large))

/-- The upper integral model may be taken from a different presentation
of the torus. The given lower Levi and the ambient model are unchanged. -/
theorem placed (h : Z.Integral) (L₀ : Y₁.cover.Level N.models.model) :
    ∃ L' : Y₁.cover.Level N.models.model, L'.levi = L₀.levi ∧ L'.Placed Z.top.symm := by
  obtain ⟨T₀, t, ht⟩ := h
  obtain ⟨L₁⟩ := T₀.level N Y₁.cover
  have he : Z.M.pin.inclusion ≫ Z.top.symm.hom ≫ Y₁.cover.f ≫ U₁.f ≫ N.large =
      t ≫ (T₀.centralizerModel N).t := by
    rw [T₀.torus_eq N, ← Category.assoc t, ← ht]
    simp only [Category.assoc]
    rfl
  obtain ⟨L₂, -, hL⟩ := L₁.exists_placed Z.top.symm t he
  let L' : Y₁.cover.Level N.models.model :=
    { L₀ with
      S := L₂.S
      red := L₂.red
      hom := L₂.hom
      level := L₂.level
      Z := L₂.Z
      z := L₂.z
      maximal := L₂.maximal
      model := L₂.model
      reductive := L₂.reductive
      integral := L₂.integral }
  exact ⟨L', rfl, hL⟩

/-- The realization with adjoint face and a split stage for the integral pinning. -/
structure AdjointSquare where
  level : Y₁.cover.Level N.models.model
  adjoint : level.Adjoint Z.top.symm
  pinning : LiePinnedModel adjoint.target adjoint.model
  stage : pinning.SplitStage

theorem exists_adjointSquare (ext : PinnedLeviExtensionStatement) (ch : Z.M.RationalChamber)
    (h : Z.Integral) (L₀ : Y₁.cover.Level N.models.model) : Nonempty (Z.AdjointSquare Y₁) := by
  obtain ⟨L', -, hL⟩ := Z.placed Y₁ h L₀
  obtain ⟨Q₁⟩ := L'.exists_adjoint Z.top.symm ext ch
  obtain ⟨p₁, ⟨s₁⟩⟩ := Q₁.pinning hL
  exact ⟨L', Q₁, p₁, s₁⟩

namespace AdjointSquare
variable {Z Y₁} (B : Z.AdjointSquare Y₁)

def square : CoverSquare U₁ N A₀ :=
  Z.square Y₁ B.level B.adjoint.pinned B.adjoint.model B.adjoint.quotient B.adjoint.projects

def face : B.square.pinned.Face := B.adjoint.face

end AdjointSquare
end PinnedShift
end Attached

namespace Descent.Covers
variable (Z : Attached.PinnedShift R.placement.lower H.base)

/-- A common shift together with all its adjoint squares. -/
structure AdjointFamily where
  atTwist : ∀ b, Z.AdjointSquare (N := H.attached (R.common.z b)) (H.realization (R.common.z b))

theorem exists_adjointFamily (ext : PinnedLeviExtensionStatement) (ch : Z.M.RationalChamber)
    (h : Z.Integral) (hl : H.Levels) : Nonempty (H.AdjointFamily Z) := by
  refine ⟨⟨fun b => Classical.choice ?_⟩⟩
  exact Z.exists_adjointSquare (N := H.attached (R.common.z b)) (H.realization (R.common.z b))
    ext ch h (Classical.choice (hl _))

namespace AdjointFamily
variable {H Z} (B : H.AdjointFamily Z) (b : Fin (Nat.card {k // K.pairs.survives k}))

def square : H.CoverSquare b := (B.atTwist b).square

def face : (B.square b).position.V₁.Face := (B.atTwist b).face

def pinning : LiePinnedModel (B.square b).position.N (B.square b).position.H₁ :=
  (B.atTwist b).pinning

def stage : (B.pinning b).SplitStage := (B.atTwist b).stage

end AdjointFamily
end Descent.Covers
end PinnedLevi.GeometricTarget.CompactFamily
end Unramified
end Langlands.Endoscopy.Weighted
