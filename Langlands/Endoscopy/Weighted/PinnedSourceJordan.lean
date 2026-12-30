import Langlands.Endoscopy.Weighted.PinnedGeometricJordan
import Langlands.Endoscopy.Weighted.PinnedContributingTransfer
import Langlands.Endoscopy.Weighted.DiagramFrameSupport

/-! # Matching the torsion part at a surviving exponential representative -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe a b d e w u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget
open Langlands.Geometry.Building TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular) (hp : D.HasPinning)
  (row : W.Row j) (hn : D.HasRootNorms)
local notation "γ₀" => W.point (P.L.q j.val)
open Nonstandard GeometricLie DiagramOriginalDirection
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
open DiagramGeometricClassProof DiagramRemovalProof
open scoped GroupScheme.Lie.FieldLie RationalLie GeometricLie

variable {j} {n : ℕ} {X : Type u} {S : SurvivingClasses P j (fun _ : Fin n => X)}
  {y : Fin n} (A₁ : ExponentialPosition J L S y) (x : X)

/-- The point of the diagram locus given by the surviving source itself. -/
def sourceDiagram (hp : D.HasPinning) (row : W.Row j)
    (S : SurvivingClasses P j (fun _ : Fin n => X)) (y : Fin n) (x : X) : C.O.diagramLocus γ₀ :=
  (W.rowEquiv j hp row).symm ⟨S.ϕ ⟨y,x⟩, S.locus _⟩

include row in
theorem sourceDiagram_val : (W.sourceDiagram hp row S y x).val = J.geometric C.O (S.source ⟨y,x⟩) := by
  let δ := W.sourceDiagram hp row S y x
  have h : P.L.incl (W.leviPoint j hp δ) = S.ϕ ⟨y,x⟩ :=
    (W.rowEquiv_val j hp row δ).symm.trans (congrArg Subtype.val
      ((W.rowEquiv j hp row).apply_symm_apply _))
  exact (W.leviPoint_spec j hp δ).1.symm.trans
    (congrArg (J.geometric C.O) (P.L.injective (h.trans (S.incl_source _).symm)))

theorem geometric_origin : J.geometric C.O A₁.row.η₀ =
    (space T).left (twistRationalMap F D.G A₁.P.x) ((space T).left C.O.x C.O.δ) := by
  have h : A₁.row.η₀ = P.L.P.left (J.group A₁.P.x) J.base := by
    apply P.L.injective
    rw [A₁.origin, J.incl, J.point, ← J.origin, CentralizerPoint.point, E.left]
    rfl
  rw [h, J.geometric_left, J.geometric_base, J.extend_group]

include hp hn in
/-- Recover both factors of the exponential row by applying the frame
logarithm at the source and comparing the two ambient Jordan decompositions. -/
theorem source_jordan {gamma : D.H.affinePoints 𝔸} {I : DiagramJordan D gamma} {R : DiagramFrame D}
    (U₁ : R.Logarithm I) (h : R.Joins C.O gamma (J.geometric C.O (S.source ⟨y,x⟩))) :
    U₁.leviResidual (W.frames hp).model (S.source ⟨y,x⟩) = A₁.row.η₀ ∧
      U₁.factor = A₁.row.u x := by
  have hd := pinnedDecomposition T _ (corootCorrection T J.coroot) L
  have := hd.topological
  have := hd.separated
  obtain ⟨pos⟩ := (J.position L).1
  have h₁ := U₁.ambient_jordan (W.frames hp).model (S.source ⟨y,x⟩)
    (D.bounds_of_norms T hn).1 pos h
  rw [S.incl_source] at h₁
  have h₂ : IsTwistedJordan (residueChar F) P.R.space (J.originChart L).x (S.ϕ ⟨y,x⟩)
      (E.space A₁.P.point) (E.ambient (rationalPoints.map m (A₁.row.u x))) := by
    have hj := A₁.L.jordan_of_pair A₁.low.hom (Y := A₁.row.x x) (u := A₁.row.u x)
      (A₁.row.image x) (A₁.factor x)
    refine ⟨?_, ?_, hj.finite, ?_⟩
    · exact (E.space.apply_symm_apply _).symm.trans
        ((congrArg E.space hj.factor).trans (E.left _ _))
    · exact (E.right _ _).symm.trans ((congrArg E.space hj.commute).trans (E.left _ _))
    · exact DiagramMatchingRow.isTopUnipotent_map E.ambient.toMonoidHom E.ambient.continuous hj.unipotent
  obtain ⟨he, hu⟩ := ((twistedJordan _ (residueChar_prime F) P.R.space _ _ pos.realization).2
    _ _ _ h₁).1 _ _ h₂
  exact ⟨P.L.injective (he.trans A₁.origin.symm), J.group.injective (Subtype.ext hu)⟩

variable {W} {Q : DiagramJordan D (W.point (P.L.q j.val))}
  (B : W.JordanPinning j Q A₁.shift.m)

/-- The composite conjugator takes the source torus to the reference torus. -/
def frameConjugator (R : DiagramFrame D) : D.G.affinePoints 𝔸 :=
  D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) 𝔸 R.g₀ *
    R.Gsc.affinePointsTarget (R.l ≫ R.j) 𝔸 R.g₁

/-- A lift of the quotient coordinate which is compatible with the actual
prime-to-residue-characteristic part of the surviving source. -/
structure SourcePlacement (hp : D.HasPinning) (row : W.Row j)
    (A₁ : ExponentialPosition J L S y) (B : W.JordanPinning j Q A₁.shift.m) (x : X) where
  place : B.Placement (W.sourceDiagram hp row S y x)
  torsion : J.geometric C.O A₁.row.η₀ = (space T).conj (frameConjugator place.frame)
    ((space T).left (affinePointsTarget D.T.toGrp D.t 𝔸 place.ν) C.O.δ)

include hn in
theorem exists_sourcePlacement : Nonempty (SourcePlacement hp row A₁ B x) := by
  obtain ⟨p₀⟩ := B.exists_placement hp row hn (W.sourceDiagram hp row S y x)
  let R := p₀.frame
  let I := Q.conjugate p₀.fibre (W.rational _) B.y B.rational
  have h : R.Joins C.O (MulAut.conj B.y γ₀) (J.geometric C.O (S.source ⟨y,x⟩)) := by
    rw [← W.sourceDiagram_val hp row x]
    exact p₀.joins
  obtain ⟨U₁⟩ := R.exists_logarithm I (D.bounds_of_norms T hn).2 h
  have hη := (W.source_jordan hp hn A₁ x U₁ h).1
  have hj := U₁.joins h
  have he := U₁.geometric_leviResidual (W.frames hp).model (S.source ⟨y,x⟩)
  rw [hη] at he
  change J.geometric C.O A₁.row.η₀ = U₁.residual (space T) (J.geometric C.O _) at he
  rw [← he] at hj
  obtain ⟨-, -, a, hδ, hγ⟩ := hj
  let fa := affinePointsTarget R.S.toGrp (CommGroupScheme.groupHom R.f.hom) 𝔸 a
  let ν := diagramExtensionPoints (G := R.S₀.toGrp) (H := D.T.toGrp)
    (CommGroupScheme.groupHom R.c.hom) fa
  have ht : p₀.torus.t = affinePointsTarget R.S.toGrp R.π 𝔸 a := by
    apply affinePointsTarget_injective R.b R.maxU.2.1
    exact p₀.torus.image.trans (hγ.trans (affinePointsTarget_comp R.π R.b a))
  have hv : diagramExtensionPoints D.ξ ν = diagramExtensionPoints (CommGroupScheme.groupHom R.d.hom)
      p₀.torus.t := by
    rw [ht, pi_points, DiagramTorsionCoordinate.ext_hom_inv]
  refine ⟨{ place := { p₀ with ν := ν, image := hv }, torsion := ?_ }⟩
  change _ = (space T).conj (frameConjugator R) ((space T).left (affinePointsTarget D.T.toGrp D.t 𝔸 ν) C.O.δ)
  rw [affinePointsTarget_comp _ R.s₀ a] at hδ
  rw [hδ, frameConjugator, TwistedSpace.conj_mul]
  congr 1
  have hc := DiagramTorsionCoordinate.conjugatesTori_apply R.second fa
  rw [conj_left (space T) (right_origin C.O), theta_cover, hc]
  congr 1
  group
  rfl

include hn in
theorem exists_sourcePlacement_at_twist : ∃ x, Nonempty (SourcePlacement hp row A₁ B x) := by
  obtain ⟨x, _⟩ := A₁.row.reps.covers _ A₁.shift.base_mem
  exact ⟨x, exists_sourcePlacement hp row hn A₁ x B⟩

end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
