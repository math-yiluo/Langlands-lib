import Langlands.Endoscopy.Weighted.PinnedSourceAction
import Langlands.Endoscopy.Weighted.DiagramFrameComponents
import Langlands.Endoscopy.Weighted.DiagramCentralizerModelsProof
import Langlands.GroupScheme.Rational.TorusCentralizerMaximalSplit
import Langlands.GroupScheme.HomImageEmbedding

/-! # The source torus in the translated pinning -/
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
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {row : W.Row j}
open Nonstandard GeometricLie DiagramOriginalDirection
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
open DiagramGeometricClassProof DiagramRemovalProof

variable {n : ℕ} {X : Type u} {S : SurvivingClasses P j (fun _ : Fin n => X)}
  {y : Fin n} {A₁ : ExponentialPosition J L S y} {x : X}
variable {Q : DiagramJordan D (W.point (P.L.q j.val))}
  {B : W.JordanPinning j Q A₁.shift.m}

namespace SourcePlacement
open DiagramPinnedOriginProof DiagramWeylChange
attribute [local instance] DiagramOriginalDirection.affineEndo finiteEndo finiteAmbient

variable (U₁ : SourcePlacement hp row A₁ B x) (p : DiagramOriginalPinning T)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "R₀" => U₁.place.frame

/-- Send the full source torus through both frame identifications into the ambient pinning. -/
def torusIso : (𝕋).obj (R₀).S ≅ p.pin.torus := (R₀).referenceIso ≪≫ p.chart

/-- Restriction to the neutral fixed subtorus. -/
def torusMap : (𝕋).obj (R₀).W ⟶ p.pin.torus :=
  Additive.ofMul ((𝔹).map (R₀).w ≫ CommGroupScheme.groupHom (U₁.torusIso p).hom)

theorem full_square :
    (𝔹).map ((R₀).s ≫ m) ≫ U₁.conjugator.hom =
      CommGroupScheme.groupHom (U₁.torusIso p).hom ≫ p.pin.inclusion := by
  have h := conjugatesTori_map (conjugatesTori_trans (R₀).first (R₀).second) m
  unfold ConjugatesTori at h
  change _ = (CommGroupScheme.groupHom (R₀).referenceIso.hom ≫
    CommGroupScheme.groupHom p.chart.hom) ≫ p.pin.inclusion
  rw [Category.assoc, p.torus, ← Functor.map_comp]
  rw [sectionOver_eq] at h
  exact h.symm

/-- The rational frame inclusion and the geometric fixed torus map agree
under the very conjugator transporting the torsion point. -/
theorem torus_square :
    (𝔹).map ((R₀).w ≫ (R₀).s ≫ m) ≫ U₁.conjugator.hom =
      CommGroupScheme.groupHom (U₁.torusMap p) ≫ p.pin.inclusion := by
  rw [Functor.map_comp, Category.assoc, full_square]
  exact (Category.assoc ((𝔹).map (R₀).w) (CommGroupScheme.groupHom (U₁.torusIso p).hom)
    p.pin.inclusion).symm

private theorem residual (hn : D.HasRootNorms) :
    Nonempty ((R₀).ResidualTwist C.O (J.geometric C.O A₁.row.η₀)) := by
  let I := Q.conjugate U₁.place.fibre (W.rational _) B.y B.rational
  have h : (R₀).Joins C.O (MulAut.conj B.y (W.point (P.L.q j.val)))
      (J.geometric C.O (S.source ⟨y,x⟩)) := by
    rw [← W.sourceDiagram_val hp row x]
    exact U₁.place.joins
  obtain ⟨H⟩ := (R₀).exists_logarithm I (D.bounds_of_norms T hn).2 h
  have hη := (W.source_jordan hp hn A₁ x H h).1
  have he := H.geometric_leviResidual (W.frames hp).model (S.source ⟨y,x⟩)
  rw [hη] at he
  change J.geometric C.O A₁.row.η₀ = H.residual (space T) (J.geometric C.O _) at he
  rw [he]
  exact H.exists_twist (D.bounds_of_norms T hn).1 h

/-- The fixed frame torus is maximal in the actual connected centralizer.
First realize it in the Levi fixed group, then use the split-torus centralizer
description of that subgroup. -/
theorem exists_maximal (hn : D.HasRootNorms) :
    ∃ a : (R₀).W.toGrp ⟶ A₁.P.D, IsMaximalTorus a ∧
      a ≫ A₁.P.incl = (R₀).w ≫ (R₀).s ≫ m := by
  obtain ⟨H⟩ := U₁.residual hn
  have : Smooth D.G.X.hom := D.redG.smooth
  have h := H.twist.action
  conv_lhs at h => rw [H.base, geometric_origin, C.origin]
  have he := DiagramTwistedPointProof.action_coordinate (β := Aut.of T.δM) (action_one T) A₁.P.x
  have ha : A₁.P.leviAdjoint = H.twist.α :=
    Aut.ext (Iso.ext (DiagramTwistedPointProof.hom_ext_sepClosure
      (fun z => DFunLike.congr_fun (he.symm.trans h) z)))
  have hk : IsConnectedFixed A₁.P.leviAdjoint H.twist.i := ha.symm ▸ H.twist.neutral
  obtain ⟨⟨N, hN⟩, hl⟩ := (diagramCentralizerModels T A₁.P).2.2 _ _ hk
  obtain ⟨_, f, _, hf, _, _, ⟨_, b₁, _, hb⟩, _⟩ := hl N hN
  have : Mono f.hom.hom := hb.1
  have := H.red.smooth
  have := H.red.isAffineHom
  have := H.red.connectedSpace
  have hc := HomImage.isClosedSubgroup_of_mono f
  refine ⟨H.a ≫ f, H.maximal.comp_torusCentralizer H.red b₁ f hb hc, ?_⟩
  rw [Category.assoc, hf, ← Category.assoc, H.square, Category.assoc]

variable (hn : D.HasRootNorms)

/-- The frame torus in the connected centralizer of the source. -/
def inclusion : (R₀).W.toGrp ⟶ A₁.P.D := (U₁.exists_maximal hn).choose

theorem maximal : IsMaximalTorus (U₁.inclusion hn) := (U₁.exists_maximal hn).choose_spec.1

theorem inclusion_comp : U₁.inclusion hn ≫ A₁.P.incl = (R₀).w ≫ (R₀).s ≫ m :=
  (U₁.exists_maximal hn).choose_spec.2

theorem square : (𝔹).map (U₁.inclusion hn) ≫ (𝔹).map A₁.P.incl ≫ U₁.conjugator.hom =
    CommGroupScheme.groupHom (U₁.torusMap p) ≫ p.pin.inclusion := by
  rw [← Category.assoc, ← Functor.map_comp, inclusion_comp, torus_square]

end SourcePlacement
end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
