import Langlands.Representation.CuspidalInduction.BuildDirection
import Langlands.Representation.CuspidalInduction.ApartmentFlat
/-! Assemble a direction based on a single smaller middle group. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G}



open Langlands.GroupScheme.RealTorusSpace
open scoped NNReal
attribute [local instance] affineSource pointTopology
namespace Slice
variable {Z : D.CentralizerFiltration} {K : D.ReducedBuilding → Subgroup (rationalPoints G)}
    {r : ℝ≥0} (B : Slice D Z r K) (P : Plane D) {y z : D.Apartment}
    {w : TranslationSpace D.i}

structure Step (Z : D.CentralizerFiltration) (r : ℝ≥0)
    (w : TranslationSpace D.i) (y z : D.Apartment) : Prop where
  same : middle D.i w ⊓ Z.moyPrasadPlus y r = middle D.i w ⊓ Z.moyPrasadPlus z r
  grow : positive D.i w ⊓ Z.moyPrasadPlus y r ≤ positive D.i w ⊓ Z.moyPrasadPlus z r
  shrink : positive D.i (-w) ⊓ Z.moyPrasadPlus z r ≤ positive D.i (-w) ⊓ Z.moyPrasadPlus y r

theorem compatible_stage (B : Slice D Z r K) (P : Plane D) (y : D.Apartment)
    {J : Subgroup (rationalPoints G)}
    (p : parallel (P := D) P.dir w) (eq : J = middle D.i w ⊓ Z.moyPrasadPlus y r) :
    let H := K (D.apartmentMap y)
    CompatibleGroups (positive D.i P.dir ⊓ H) (positive D.i (-P.dir) ⊓ H)
      ((positive D.i w ⊓ H) ⊔ (positive D.i P.dir ⊓ J))
      ((positive D.i (-w) ⊓ H) ⊔ (positive D.i (-P.dir) ⊓ J)) := by
  rw [B.strict,eq]
  exact staged_compat B.data B.blocks y r p

def direction (B : Slice D Z r K) (P : Plane D) (hy : y ∈ P.pts) (hz : z ∈ P.pts)
    (p : parallel (P := D) P.dir w) (step : Step Z r w y z) :
    (B.model P).Direction (B.inside P hy) (B.inside P hz)
      (positive D.i w) (positive D.i (-w)) := by
  let J := middle D.i w ⊓ Z.moyPrasadPlus y r
  have first : J = middle D.i w ⊓ Z.moyPrasadPlus y r := rfl
  have g : positive D.i w ⊓ K (D.apartmentMap y) ≤
      positive D.i w ⊓ K (D.apartmentMap z) := by
    rw [B.strict,B.strict]
    exact step.grow
  have s : positive D.i (-w) ⊓ K (D.apartmentMap z) ≤
      positive D.i (-w) ⊓ K (D.apartmentMap y) := by
    rw [B.strict,B.strict]
    exact step.shrink
  exact assemble_direction (B.model P) (B.inside P hy) (B.inside P hz)
    J (positive D.i w) (positive D.i (-w))
    (compact_middle (P := D) w (strict_order B.data y r w) (B.compact y))
    (B.localInner y p (B.at_middle P hy)) (B.localPoint w y first) (B.localPoint w z step.same)
    (B.compatible_stage P y p first) (B.compatible_stage P z p step.same) g s

theorem linear_step (A : RootData Z) (r : ℝ≥0) (x : D.Apartment)
    (w : TranslationSpace D.i) {a b : ℝ} (ab : a ≤ b) :
    Step Z r w (ray (P := D) x w a) (ray (P := D) x w b) :=
  ⟨constant A x r w a b,grow A x r w ab,RootMotion.shrink A x r w ab⟩

theorem change_generic (B : Slice D Z r K) (P : Plane D)
    (p : parallel (P := D) P.dir w) (q : parallel (P := D) w P.dir)
    (hy : y ∈ P.pts) (E : AtPoint (K (D.apartmentMap y)) (B.model P).L
      (positive D.i w) (positive D.i (-w))) :
    ((B.model P).atPt _ (B.inside P hy)).D.Compatible E.D := by
  have test := same_compat B.data B.blocks y r p q
  dsimp only at test
  rw [← B.strict] at test
  exact AtPoint.compat_from_groups ((B.model P).atPt _ (B.inside P hy)) E test

end Slice
end CuspidalInduction.RootMotion
