import Langlands.Endoscopy.Weighted.DiagramFrameClasses
import Langlands.Endoscopy.Weighted.DiagramFrameTorus
import Langlands.GroupScheme.Rational.SplitTorusCentralizerReductiveProof

/-! # Realization of a split direction of the frame in the rebased group -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField TwistedConjugacy RationalLie
open Langlands.Endoscopy.Weighted.Unramified

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500

namespace DiagramFrameOrbit
variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

/-- Realize the centralizer of a split direction with a generic cocharacter. -/
theorem exists_levi (hG : IsConnectedReductive G) (a : T.toGrp ⟶ G) (ha : IsSplitSubtorus a) :
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (f : H ⟶ G),
      IsConnectedReductive H ∧ (torusCentralizer a).IsRepresentedBy f := by
  have := hG.isAffineHom
  have := hG.smooth
  have := hG.connectedSpace
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨ν, hν⟩ := ha.1.exists_cocharacter_centralizer_eq a
  have hf := Dynamic.Affine.isRepresentedBy_centralizerHom (CommGroupScheme.groupHom ν ≫ a)
  rw [hν] at hf
  exact ⟨_, _, splitTorusCentralizerReductive F G hG T a ha.1 _ _ hf, hf⟩

end DiagramFrameOrbit

namespace DiagramFrame.Logarithm.Parameter.TorusAt
attribute [local instance] diagramTopology affineG affineW
universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma} {L : P.Logarithm I} {A : L.Parameter O δ}
  {V : A.Family} {i : V.Y} {R : A.residual.twist.Rebase (V.t i)}
  {x : A.orbitAt R} (U : A.TorusAt R x)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (a : T.toGrp ⟶ P.W.toGrp) (ha : IsSplitSubtorus a)

/-- The smaller group and inclusion, with the specified split direction
and the exact lift of the chosen rational vector. -/
structure Placement where
  lower : V.Restriction i R
  identifies : torusCentralizer lower.a = torusCentralizer (a ≫ U.j)
  image : letI := R.red.isAffineHom
          Lie.targetMapLinear lower.f F lower.x = x.val

include ha in
theorem exists_placement : Nonempty (Placement (V := V) (i := i) U a) := by
  have := R.red.isAffineHom
  have h : IsSplitSubtorus (a ≫ U.j) := ⟨ha.1, ha.2.comp U.maximal.2.1⟩
  have := h.2.isAffineHom
  obtain ⟨H, f, hr, hf⟩ := DiagramFrameOrbit.exists_levi R.red _ h
  have hle : SubgroupFunctor.range (a ≫ U.j) ≤ Lie.elementCentralizer R.twist.D x.val.toMul := by
    rw [← U.full.2]
    exact SubgroupFunctor.range_comp_le _ _
  let z := Lie.torusCentralizerTangentFactor (a ≫ U.j) f hf x.val.toMul hle
  have := hr.isAffineHom
  have hz : Lie.targetMapLinear f F (Additive.ofMul z) = x.val :=
    congrArg Additive.ofMul (Lie.targetMap_torusCentralizerTangentFactor _ f hf x.val.toMul hle)
  exact ⟨⟨⟨H, hr, T, a ≫ U.j, h, f, hf, Additive.ofMul z, hz.symm ▸ x.property⟩, rfl, hz⟩⟩

end DiagramFrame.Logarithm.Parameter.TorusAt
end Langlands.Endoscopy.Weighted
