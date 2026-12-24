import Langlands.Endoscopy.Weighted.PinnedDiagram
import Langlands.Endoscopy.Weighted.DiagramOriginalDirection

/-! # The original centralizer point in pinned coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts

attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

universe a b d e v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace PinnedLevi
open Langlands.Geometry.Building TwistedConjugacy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "i₀" => twistRationalMap F D.G
local notation "R₀" => J.originChart L

/-- The original rational Levi coordinate in the ambient compact chart,
with the geometric and algebraic identifications at the same point. -/
structure Base (J : PinnedLevi T E) (Q : DiagramUnramified C.O ε) where
  point : CentralizerPoint T ((J.originChart L).i.comp E.ambient.toMonoidHom)
    ((J.originChart L).x ∘ E.space)
  base : (space T).left (i₀ point.x) Q.point.twist.origin = Q.point.twist.base
  action : point.leviAdjoint = Q.point.twist.α

variable (Q : DiagramUnramified C.O ε)

theorem adjoint_base (x : rationalPoints D.G)
    (hx : (space T).left (i₀ x) Q.point.twist.origin = Q.point.twist.base) :
    Aut.of (T.δM ≪≫ D.G.innerIso x) = Q.point.twist.α := by
  have hc : D.G.constantPoint x (SplitExistence.extPoint Ω) = i₀ x := by
    apply Over.OverMorphism.ext
    change baseMap F Ω ≫ x.left = baseMap F Ω ≫ (rationalCoeffEquiv F D.G x).left
    rw [rationalCoeffEquiv_left]
  have : Smooth D.G.X.hom := D.redG.smooth
  have : IsReduced D.G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ D.G.X.hom
  apply Aut.ext
  apply Iso.ext
  apply Grp.hom_ext
  apply SplitExistence.ext_of_extPoints Ω
  intro z
  change z ≫ (T.δM.hom ≫ (D.G.innerIso x).hom).hom.hom =
    D.G.affinePointsTarget Q.point.twist.α.asIso.hom 𝔸 z
  rw [← Q.point.twist.action, ← hx, TwistedSpace.ad_left, Grp.comp_hom_hom,
    ← Category.assoc, comp_innerIso_hom, hc]
  change _ = i₀ x * ((space T).ad Q.point.twist.origin).toMonoidHom z * _
  rw [Q.point.twist.originAction, Q.point.action, C.compatible.action]
  rfl

/-- Use the ambient prime-to-residue-characteristic torsion test on the
translate of the pinned origin by the integral coordinate of the point. -/
theorem Target.finite_base (R : Target J C) (realize : DiagramLeviRealizationStatement.{a,b,d,e,0,0})
    (hw : WaldspurgerGroupBound F D.G) (x : rationalPoints D.G)
    (hx : (space T).left (i₀ x) Q.point.twist.origin = Q.point.twist.base) :
    DiagramTorsion (residueChar F) ((R₀).x (E.space (A.left (rationalPoints.map m x) U.origin))) := by
  have h := pinnedDecomposition T _ (corootCorrection T J.coroot) L
  have := h.topological
  have := h.separated
  have hfin := ((realize hw).2 R.diagram R.model Q.point.twist Q.point.origin (J.position L).1).2.1
  let y := P.L.P.left (J.group x) J.base
  have he : R.diagram.coordinates.geometric y = Q.point.twist.base := by
    change J.geometric C.O (P.L.P.left (J.group x) J.base) = _
    rw [J.geometric_left, J.extend_group, J.geometric_base, ← Q.point.origin, hx]
  have hf : IsOfFinOrder (diagramTwistedCoordinate (space T) C.O.δ
      (R.diagram.coordinates.geometric y)) := by
    rw [he]
    obtain ⟨n, hn, _, hp⟩ := Q.point.torsion
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hp⟩
  have ht := hfin y hf
  dsimp only [y] at ht
  rw [J.incl, J.point] at ht
  rw [E.left, J.origin]
  exact ht

/-- The point in the diagram unit determines an original centralizer
before the choice of any matching or twist family. -/
theorem Target.exists_base (R : Target J C) (realize : DiagramLeviRealizationStatement.{a,b,d,e,0,0})
    (hw : WaldspurgerGroupBound F D.G) : Nonempty (Base J Q) := by
  obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := Q.point.unit
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := T.isConnectedReductive_ambient.smooth
  obtain ⟨D', k, hk, -, hs, ha⟩ := exists_smooth_fixed (T.δ ≪≫ G.innerIso (rationalPoints.map m x))
  have hr : TwistedRealization A ((R₀).i.comp E.ambient.toMonoidHom) ((R₀).x ∘ E.space) := by
    refine ⟨(R₀).compatible.embedding.comp E.ambient.toHomeomorph.isClosedEmbedding, ?_, ?_⟩
    · intro g ξ
      simp only [Function.comp_apply, E.left, (R₀).compatible.left]
      rfl
    · intro ξ g
      simp only [Function.comp_apply, E.right, (R₀).compatible.right]
      rfl
  exact ⟨⟨hr, x, J.model ▸ hx, R.finite_base Q realize hw x he, D', hs, ha, k, hk⟩,
    he, adjoint_base Q x he⟩

variable {Q}

def Base.direction (b : Base J Q) : DiagramOriginalDirection Q b.point :=
  Classical.choice (DiagramOriginalDirection.exists_direction Q b.point J.model.symm b.action)

end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
