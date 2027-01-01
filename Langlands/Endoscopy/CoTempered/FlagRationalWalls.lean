import Langlands.Endoscopy.CoTempered.FlagRationalProducts
import Langlands.Endoscopy.CoTempered.FlagWallTests

/-! # The upper flag comparison from rational chambers and local wall tests -/

noncomputable section
open MeasureTheory Filter _root_.Topology
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Langlands.Endoscopy.LocalFactor

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]

namespace FlagCompact
open BruhatTits.DynamicUnipotentContainment
local notation "pts(" j ")" => (SubgroupFunctor.range j).rationalPoints

/-- A standard point parabolic, Levi and radical realized by one rational
root presentation. The Levi can vary with the standard parabolic. -/
def StandardModel (Q : Parabolic (rationalPoints G)) : Prop :=
  ∃ (A : CommGroupScheme (Spec (CommRingCat.of F))) (M P : GroupScheme (Spec (CommRingCat.of F)))
    (a : A.toGrp ⟶ M) (l : M ⟶ P) (p : P ⟶ G) (r : ParabolicRootPresentation p l a),
    Q.P = pts(p) ∧ Q.M = pts(l ≫ p) ∧ Q.N = pts(r.radicalHom ≫ p)

variable {Q : Parabolic (rationalPoints G)}

theorem StandardModel.geometry (Z : StandardModel Q) :
    IsClosed (Q.P : Set (rationalPoints G)) ∧ Continuous Q.split.projection ∧
    Jacquet.Localization.IsLimitOfCompactSubgroups Q.N := by
  obtain ⟨A,M,P,a,l,p,r,hP,hM,hN⟩ := Z
  refine ⟨hP.symm ▸ parabolic_closed r, ?_, ?_⟩
  · have h : ∀ (U V W : Subgroup (rationalPoints G)), U = pts(p) → V = pts(l ≫ p) →
        W = pts(r.radicalHom ≫ p) → ∀ d : IsSemidirectDecomposition U V W,
          Continuous d.projection := by
      rintro _ _ _ rfl rfl rfl _
      exact projection r r.leviSubgroup_isGeometricUnipotentRadical_radicalHom
    exact h _ _ _ hP hM hN Q.split
  · rw [hN,r.range_comp_radical_eq r.leviSubgroup_isGeometricUnipotentRadical_radicalHom]
    intro S hS
    obtain ⟨W,hW,hSW⟩ := exists_compactOpenSubgroup
      (CommGroupScheme.groupHom r.splitComponentCocharacter ≫ a ≫ l ≫ p) S hS
    exact ⟨W.toSubgroup,hW,hSW⟩

end FlagCompact

namespace FlagTorus.Frame.Rectangle
variable {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)

attribute [local instance] pairMeasurable FlagSeries.affine
local notation "Y" => H.diagram
local notation "P₂" => (Y).P₂
local notation "M₀" => (P₂).D.M
local notation "Λ" => Parameters X.b k

open FlagLiftProducts
variable {m : LeviParabolic H.diagram.P₂.D.M → LeviParabolic H.diagram.P₂.D.M → ℝ≥0}
  {κ : Parameters X.b k → ℂ}

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight ArthurNormalization
open scoped Classical
universe u₁ v₁ t₁ l
variable {p : ℕ} [Fact p.Prime] {F₀ : PadicField.{u₁} p} {E : Extension F₀}
  {Index : Type t₁} {std : Index → Parabolic (rationalPoints G)}
  {t : Kind} {n : ℕ} {B₀ : Type l} [Field B₀]
local notation "S₀" => parabolicsWithLevi std M₀

local notation "d₀" => chamberDistance std M₀
local notation "vol" => volumes C.compact m

/-- Geometry of the standard chambers and of their conjugates with the
fixed Levi. -/
structure RationalChambers (std : Index → Parabolic (rationalPoints G))
    (m : LeviParabolic M₀ → LeviParabolic M₀ → ℝ≥0)
    : Prop extends H.RationalSystem (parabolicsWithLevi std M₀) m where
  models : ∀ i, FlagCompact.StandardModel (std i)
  finite : (parabolicsWithLevi std M₀).Finite
  chambers : ChamberDistance (parabolicsWithLevi std M₀) (chamberDistance std M₀)
  compatible : LeviParabolic.MeasuresCompatibleOn (parabolicsWithLevi std M₀)
    (chamberDistance std M₀) (volumes C.compact m)

namespace RationalChambers
variable {H} (Z : H.RationalChambers std m)

include Z in
theorem products : H.ProductGeometry std m :=
  ⟨Z.toRationalSystem,fun i => ⟨(Z.models i).geometry.1,(Z.models i).geometry.2.1⟩,
    Z.finite,Z.chambers,Z.compatible⟩

include Z in
theorem height (U : LeviParabolic M₀) (hu : U ∈ S₀) :
    U.HeightData C.K.toSubgroup H.sourceOrders.H := by
  obtain ⟨closed,proj,_⟩ := (Z.presented U hu).geometry C
  exact ⟨C.compact,C.K.isOpen,(Z.picture U hu).1,
    H.sourceOrders.projected_one U C.compact closed proj⟩

variable (C₀ : Conventions.{u₁,v₁} F₀ E) (A₀ : ClassicalTits.Frame t n B₀ (rationalPoints G))
  (L : Levi t n) (wt : Sum (Fin X.b.val) (Fin k) → Lattice n)
  (pair : Weight n → Pair.{u₁,v₁} F₀ E)
  (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
local notation "r₀" => normalizingFactor std M₀ C₀ (frameWeightData A₀ L wt pair cont)

include Z in
/-- Local wall tests give the comparison and all four upper products
without naming a common meromorphic realization in the hypotheses. -/
theorem upperFromWalls (criterion : UnramifiedProductCriterionStatement.{u,v,t₁})
    (axis : PadicAdjacentAxisStatement.{u₁,v₁,u,v,0,t₁,l})
    (regularity : PadicAdjacentRegularityStatement.{u₁,v₁,u,v,0,t₁,l,max u v,max u v})
    (central : PadicCentralWallsStatement.{u,0,t₁,l})
    (form : InvariantPositiveForm (P₂).A.representation)
    (hw : ∀ β ∈ (coroots t n).image (restrict L), β ≠ 0 → ∃ i, β (wt i) ≠ 0)
    (reflection : ReflectedBlockPairs C₀ L pair cont)
    (hop : ∀ P ∈ S₀, ∀ Q ∈ S₀, ∀ T, separatingLevis std M₀ P Q = {T} →
      ∀ β, β ∈ leviWeights A₀ L T (P.P ⊓ T) ↔ -β ∈ leviWeights A₀ L T (Q.P ⊓ T))
    (center : ∀ i, wt i ∈ L.splitCenter)
    (walls : Nontrivial (Sum (Fin X.b.val) (Fin k)) → CentralWalls std M₀ H.sourceOrders.H A₀ L wt)
    (W : WallTests std C.K.toSubgroup H.sourceRep vol r₀)
    (hk : D.g ∈ C.K) (hm : H.MassTests m) (hκ : AnalyticOnNhd ℂ κ Set.univ)
    (nz : ∃ x, κ x ≠ 0) (T : H.ScalarTests r₀ κ) :
    Nonempty ((Y).reorder.change.Comparison (exponents X.b e 0)) ∧
    OffZeros (fun p => (∀ i, (p i).re = 0) → Nonempty ((Y).upper.rectangle p).FourProducts) := by
  let J := H.arthurRationalSource hk hm Z.chambers C₀ A₀ L wt pair cont hw Z.toRationalSystem hκ nz T
  apply CommonSource.upperOfAdjacent Z.products C₀ A₀ L wt pair cont criterion axis hw J
  exact WallTests.adjacent (A := A₀) (std := std) (wt := wt) (C := C₀) (pair := pair) (cont := cont)
    H.sourceOrders (P₂).A.representation form (P₂).A.isSmooth (P₂).closedLevi Z.height
    Z.chambers hw reflection hop W H.source_twists (fun U hu => (Z.picture U hu).2)
    regularity central center (fun i => (Z.models i).geometry.2.2) walls J.mer J.integral

end RationalChambers
end FlagTorus.Frame.Rectangle
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
