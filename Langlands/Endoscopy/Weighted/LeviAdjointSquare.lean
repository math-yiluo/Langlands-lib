import Langlands.Endoscopy.Weighted.CoverPinnedModel
import Langlands.Endoscopy.Weighted.LeviInducedCancellation

/-! # Constructing the adjoint square for weighted cancellation -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CoveringLevi

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie

universe v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open CentralizerArrangement CentralizerArrangement.CoverCells
open CentralizerArrangement.CoverCells.Heights CentralizerArrangement.CoverCells.Heights.Measures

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


open Nonstandard LocalDuality GaloisPointComparison LocalGalois LocalGalois.Separable

variable {N₀ : DiagramPinned F (SeparableClosure F)}

/-- Generic identifications for the covering group and its standard Levi.
    The torus through the integral cells lies in the ambient pinning. -/
structure AdjointDiagram (D : Cv.TorusModel) (M₀ N₀ : DiagramPinned F (SeparableClosure F)) where
  ambient : DiagramPinned F (SeparableClosure F)
  ν : ambient.datum.Y
  levi : DiagramStandardFace ambient M₀ ν
  dominant : ∀ i ∈ ambient.datum.simple, 0 ≤ ambient.datum.datum.root' i ν
  adj : DiagramAdjointMap ambient N₀
  chamber : N₀.RationalChamber
  iso : Cv.cover ≅ ambient.group
  torus : SubgroupFunctor.range ((D.tR ≫ Cv.iR) ≫ iso.hom) ≤
    SubgroupFunctor.range ambient.pin.inclusion

namespace AdjointDiagram
variable (V : AdjointDiagram D M₀ N₀)

/-- The adjoint model, the two relative quotients, and a splitting stage of
    its pinned torus. These choices precede the choice of regular class. -/
structure Models where
  H₀ : LocalFieldIntegralModel F N₀.group
  quotient : RationalLie.CoverLieMotion.CommonAdjoint D.hom H₀
  projects : (Cv.πD ≫ Cv.d) ≫ quotient.p = V.iso.hom ≫ V.adj.π
  pinned : LiePinnedModel N₀ H₀
  stage : pinned.SplitStage

omit [CharZero F] in
theorem exists_models : Nonempty V.Models := by
  have hπ := Weighted.CoverLieMotion.adjoint_of_isogeny (V.adj.isogeny.iso_comp V.iso)
    Cv.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple V.adj.adjoint
  obtain ⟨H₀, U, hu⟩ := RationalLie.CoverLieMotion.exists_common Cv.isCover D.hom
    C.reductive D.reductive hπ
  have hm := D.maximal.comp_iso V.iso
  have : Mono ((D.tR ≫ Cv.iR) ≫ V.iso.hom).hom.hom := hm.2.1.mono_overHom
  have : Mono V.ambient.pin.inclusion.hom.hom := V.ambient.closed_torus.mono_overHom
  let f := SubgroupFunctor.factorOfRangeLE V.torus
  have hf : f ≫ V.ambient.pin.inclusion = (D.tR ≫ Cv.iR) ≫ V.iso.hom :=
    SubgroupFunctor.factorOfRangeLE_comp V.torus
  have : IsIso f := hm.2.2 _ _ f V.ambient.maximal_ground.1 V.ambient.closed_torus hf
  have ht := IsIsogeny.comp (isCentralIsogeny_of_isIso f).isIsogeny V.adj.isogeny_torus
  have he : (D.tR ≫ Cv.iR) ≫ (Cv.πD ≫ Cv.d) ≫ U.p =
      (f ≫ CommGroupScheme.groupHom V.adj.torus) ≫ N₀.pin.inclusion := by
    rw [hu, ← Category.assoc, ← hf, Category.assoc, V.adj.square, Category.assoc]
  obtain ⟨W⟩ := LiePinnedModel.of_isogeny U.original.isReductive_target D.torusModel
    D.torusReductive (D.torusIntegral.comp (D.hom.comp U.q)) _ ht he
  exact ⟨⟨H₀, U, hu, W, W.exists_stage.some⟩⟩

namespace Models
variable {V} (W : V.Models)

/-- A compatible generic identification of the covering Levi supplies the
    square for this alignment with its original quotient maps. -/
def square (R : PinnedAlignment S B₀ Δ) (h : Cv.iR ≫ V.iso.hom = R.iso.hom ≫ V.levi.incl) :
    R.AdjointSquare D N₀ W.H₀ where
  ambient := V.ambient
  ν := V.ν
  levi := V.levi
  dominant := V.dominant
  adj := V.adj
  chamber := V.chamber
  quotient := W.quotient
  commutes := by rw [W.projects, ← Category.assoc, h, Category.assoc]

variable [IsAffine N₀.group.X.left] [IsAffineHom M.X.hom] [IsAffine M₀.group.X.left]
  [∀ y, Fintype (J y)] {B₁ : ∀ y x, ClassChart B₀ y x} (I : IntegralFamily S B₁ Z)
  {C₀ : ShiftedClass M₀ Y₀} {P₀ : C₀.PinnedChart T₀}

/-- Once the extension contains the fixed splitting stage, the original
    weighted family vanishes for every such compatible ramified chart. -/
theorem vanishes (R : PinnedAlignment S B₀ P₀.target)
    (h : Cv.iR ≫ V.iso.hom = R.iso.hom ≫ V.levi.incl)
    {y : Fin n} (p : C₀.Presentation (B₀.R y) (fun z => R.vector (B₀.incl y z)))
    (hm : ∀ x, CompactUnit (B₁ y x).orbit.dh) (hroot : P₀.target.NeutralRoots)
    (hr : ∃ σ ∈ separableInertia F, (pinningStar C₀.h.pin σ).val ≠ 1)
    (field : W.stage.field.toIntermediateField ≤
      (IsScalarTower.toAlgHom F P₀.L (SeparableClosure F)).fieldRange) :
    PinnedAlignment.AdjointSquare.Vanishes R I :=
  (W.square R h).vanishes_at_stage I p hm hroot hr W.stage field

end Models
end AdjointDiagram
end Langlands.Endoscopy.Weighted.CoveringLevi
