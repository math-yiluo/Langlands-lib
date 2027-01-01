import Langlands.Endoscopy.Weighted.GeometricDiscCoordinates
import Langlands.Endoscopy.Weighted.CyclicDiscExtension
import Langlands.Endoscopy.Weighted.CurveCyclicLoops
import Langlands.Endoscopy.Weighted.ProjectedDisc
import Langlands.Endoscopy.Weighted.SelfTestSections
import Langlands.Ngo.Hitchin.KernelGluingDisc

/-! # Comparing a geometric coordinate with a projected disc -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open Langlands.Ngo.Hitchin.DiscProduct Langlands.Ngo.Hitchin.KernelGluing
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Endoscopy.Weighted.CurveFrame.BranchChoice
attribute [local instance] placeAlgebra
variable {k : Type u} [Field k] [Finite k] {X : Over (Spec (.of k))}
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (δ : ∀ x : Places X, Coordinate X x.val) {x : Places X} {n : ℕ} (B : BranchChoice X x n)
  (i : Fin (n+1))

local notation "K₀" => X.left.residueField x.val
local notation "Ω₀" => AlgebraicClosure k
local notation "A₀" => CommAlgCat.of Ω₀ Ω₀
local notation "t₀" => fieldMap (k := k) Ω₀
local notation "Y₀" => geometricCurve X
local notation "f₀" => Over.hom (family Y₀ (test A₀))

private local instance smoothBase : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
private local instance finitePlace : Finite (X.left.residueField x.val) := by
  have := place_finite X x
  exact Module.finite_of_finite k

/-- All geometric embeddings in the order of the cyclic projections. -/
def orderedEmbeddings : Fin (n+1) ≃ Embeddings X x := by
  letI := B.embedding.toRingHom.toAlgebra
  letI : IsScalarTower k K₀ Ω₀ := IsScalarTower.of_algebraMap_eq fun z => (B.embedding.commutes z).symm
  exact CyclicDisc.embeddings k K₀ Ω₀ B.degree

abbrev point : BranchSplitting.Closed (geom X) := geometricPlaces X ⟨x,B.orderedEmbeddings i⟩
local notation "p₀" => residuePoint X x (B.orderedEmbeddings i)
local notation "y₀" => Subtype.val (B.point i)

/-- Extend the coordinate on the ground curve to the selected geometric embedding. -/
def branchDisc : FormalDisc X t₀ := by
  letI := B.embedding.toRingHom.toAlgebra
  letI : IsScalarTower k K₀ Ω₀ := IsScalarTower.of_algebraMap_eq fun z => (B.embedding.commutes z).symm
  exact CyclicDisc.extended k K₀ Ω₀ B.degree i (δ x).disc

omit [IsSeparated X.hom] in
theorem branchDisc_point : (B.branchDisc δ i).point = (p₀).left := by
  let _ := B.embedding.toRingHom.toAlgebra
  let _ : IsScalarTower k K₀ Ω₀ := IsScalarTower.of_algebraMap_eq fun z => (B.embedding.commutes z).symm
  unfold branchDisc
  rw [CyclicDisc.extended_point, (δ x).centre]
  rfl

/-- The coordinate at the corresponding closed point of the geometric curve. -/
def branchCoord : Coordinate Y₀ y₀ :=
  coordinate X t₀ p₀ (B.branchDisc δ i) (B.branchDisc_point δ i)

theorem coordinates_point : geometricCoordinates X δ y₀ = B.branchCoord δ i :=
  geometricCoordinates_apply X δ ⟨x,B.orderedEmbeddings i⟩

/-- The disc comparison includes the inverse Frobenius correction on coefficients. -/
def discChange : whole Y₀ y₀ A₀ ≅ (projectedDisc X δ x (B.project i)).left := by
  letI := B.embedding.toRingHom.toAlgebra
  exact wholeIso X t₀ p₀ A₀ ≪≫ CyclicDisc.untwistDisc k K₀ Ω₀ i

def punctureChange : punctured Y₀ y₀ A₀ ≅ (projectedPuncture X δ x (B.project i)).left := by
  letI := B.embedding.toRingHom.toAlgebra
  exact puncturedIso X t₀ p₀ A₀ ≪≫ CyclicDisc.untwistPuncture k K₀ Ω₀ i

theorem discChange_over :
    (B.discChange δ i).hom ≫ (projectedDisc X δ x (B.project i)).hom =
      discMap Y₀ y₀ A₀ (B.branchCoord δ i) ≫ f₀ := by
  let _ := B.embedding.toRingHom.toAlgebra
  let _ : IsScalarTower k K₀ Ω₀ := IsScalarTower.of_algebraMap_eq fun z => (B.embedding.commutes z).symm
  change _ = discMap Y₀ (markPoint X t₀ p₀) A₀
    (coordinate X t₀ p₀ (B.branchDisc δ i) (B.branchDisc_point δ i)) ≫ f₀
  rw [discMap_eq, Category.assoc, FormalDisc.familyMap_snd, DiscLoop.selfTest_comp]
  unfold branchDisc
  rw [CyclicDisc.extended_map]
  exact Category.assoc _ _ _

theorem punctureChange_comm :
    (Loop.puncture (atPoint Y₀ y₀ A₀)).left ≫ (B.discChange δ i).hom =
      (B.punctureChange δ i).hom ≫ (projectedIncl X δ x (B.project i)).left := by
  let _ := B.embedding.toRingHom.toAlgebra
  change (Loop.puncture (atPoint Y₀ (markPoint X t₀ p₀) A₀)).left ≫
      (wholeIso X t₀ p₀ A₀).hom ≫ (CyclicDisc.untwistDisc k K₀ Ω₀ i).hom =
    ((puncturedIso X t₀ p₀ A₀).hom ≫ (CyclicDisc.untwistPuncture k K₀ Ω₀ i).hom) ≫
      (Loop.puncture (CommAlgCat.of K₀ Ω₀)).left
  rw [← Category.assoc, puncture_comm, Category.assoc, Category.assoc]
  exact congrArg (fun g => (puncturedIso X t₀ p₀ A₀).hom ≫ g)
    (CyclicDisc.untwist_inclusion k K₀ Ω₀ i)

variable [IsIntegral (geom X)] [NoetherianSpace (geom X)]
  (γ : ∀ y : geom X, Coordinate (geometricCurve X) y)
  (hc : γ (B.point i).val = B.branchCoord δ i)
private local instance integralCurve : IsIntegral (geometricCurve X).left :=
  inferInstanceAs (IsIntegral (geom X))
private local instance noetherianCurve : NoetherianSpace (geometricCurve X).left :=
  inferInstanceAs (NoetherianSpace (geom X))
private local instance smoothCurve : SmoothOfRelativeDimension 1 (geometricCurve X).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.fst t₀ X.hom))
private local instance separatedCurve : IsSeparated (geometricCurve X).hom :=
  inferInstanceAs (IsSeparated (Limits.pullback.fst t₀ X.hom))
local notation "F₀" => closedDiagram Y₀ γ

include hc in
/-- Projection of the full geometric disc to the corresponding cyclic component. -/
def discComparison :
    (Over.map f₀).obj ((F₀).disc (B.point i)) ≅ projectedDisc X δ x (B.project i) :=
  Over.isoMk (B.discChange δ i) (by
    change _ = discMap Y₀ y₀ A₀ (γ y₀) ≫ f₀
    rw [hc]
    exact B.discChange_over δ i)

include hc in
/-- Projection of the geometric puncture to the corresponding cyclic component. -/
def punctureComparison :
    (Over.map f₀).obj ((F₀).puncture (B.point i)) ≅ projectedPuncture X δ x (B.project i) :=
  Over.isoMk (B.punctureChange δ i) (by
    change _ = ((Loop.puncture (atPoint Y₀ y₀ A₀)).left ≫ discMap Y₀ y₀ A₀ (γ y₀)) ≫ f₀
    rw [hc, Category.assoc, ← B.discChange_over δ i, ← Category.assoc, B.punctureChange_comm δ i,
      Category.assoc, Over.w])

theorem comparison_comm :
    (Over.map f₀).map ((F₀).incl (B.point i)) ≫ (B.discComparison δ i γ hc).hom =
      (B.punctureComparison δ i γ hc).hom ≫ projectedIncl X δ x (B.project i) :=
  Over.OverMorphism.ext (B.punctureChange_comm δ i)

end Langlands.Endoscopy.Weighted.CurveFrame.BranchChoice
