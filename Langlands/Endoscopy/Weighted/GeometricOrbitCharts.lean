import Langlands.Endoscopy.Weighted.GeometricBranchLoops
import Langlands.Endoscopy.Weighted.GeometricPrincipalAction

/-! # From the local ambient models to geometric integral charts -/

noncomputable section
universe u t w
open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open Langlands.Ngo.Hitchin.DiscProduct Langlands.Ngo.Hitchin.DiscLoop
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical Langlands.Ngo.Hitchin.HiggsPair
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 210000

namespace Langlands.Endoscopy.Weighted.CurveFrame.OrbitCoordinates
open LangSubgroup LangSubgroup.IndexedOrbits

variable {k : Type u} [Field k] [Finite k] {X : Over (Spec (.of k))}
  [SmoothOfRelativeDimension 1 X.hom] {δ : ∀ x : Places X, Coordinate X x.val}
  {n : Places X → ℕ} {B : ∀ x, BranchChoice X x (n x)} {H : CommGroupScheme X.left}
  {G : Places X → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
  {J : Places X → Type u} [∀ i, CommGroup (J i)] {I : Places X → Type t}
  {Y : Places X → Type w} [∀ i, AddCommGroup (Y i)]
  {O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i)}
  (T : OrbitCoordinates X δ B H O) (M : GroupScheme X.left)

/-- Ambient loop coordinates with the comparison on centralizers induced by a
homomorphism over each original disc. -/
structure Ambient where
  point : ∀ x, G x ≃* (Loop.loop (discGroup X δ x M)).obj (B x).coeff
  level : ∀ x g, g ∈ (S x).integral ↔ point x g ∈ Loop.integral (discGroup X δ x M) (B x).coeff
  incl : ∀ x, discGroup X δ x H.toGrp ⟶ discGroup X δ x M
  embed : ∀ x j, point x ((O x).orbits.embed j) = T.point x j ≫ (incl x).hom.hom

namespace Ambient
variable {T M} [IsSeparated X.hom] [IsIntegral (geom X)] [NoetherianSpace (geom X)]
  (A : T.Ambient M) {U : GroupScheme (geometricCurve X).left}
  (e : (baseChange (family (geometricCurve X)
    (test (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k)))).hom).obj
      (familyGroup X M (GeometricPicard.test k)) ≅
        familyGroup (geometricCurve X) U (test (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k))))

local notation "Ω₀" => AlgebraicClosure k
local notation "A₀" => CommAlgCat.of Ω₀ Ω₀
local notation "Y₀" => geometricCurve X
local notation "t₀" => fieldMap (k := k) Ω₀
local notation "γ₀" => geometricCoordinates X δ
local notation "X₀" => BranchSplitting.Closed (geom X)
local notation "U₀" => familyGroup Y₀ U (test A₀)
local notation "y₀" => branchPoint B
local notation "d₀" => fun y : X₀ => FamilyDisc.discMap Y₀ (Subtype.val y) A₀ (γ₀ (Subtype.val y))
local notation "K₀" => fun y : X₀ => CommRingCat.of (atPoint Y₀ (Subtype.val y) A₀)
private local instance smoothCurve : SmoothOfRelativeDimension 1 (geometricCurve X).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.fst t₀ X.hom))

/-- Ambient coordinates on one geometric branch, with its coefficient rotation. -/
def loops (b : Branch n) : G b.1 ≃*
    (Loop.loop (k := K₀ (y₀ b)) ((baseChange (d₀ (y₀ b))).obj U₀)).obj (selfTest (K₀ (y₀ b))) :=
  (A.point b.1).trans ((B b.1).branchLoops δ b.2 M e)

theorem loops_integral (b : Branch n) (g : G b.1) :
    A.loops e b g ∈ Loop.integral (k := K₀ (y₀ b)) ((baseChange (d₀ (y₀ b))).obj U₀)
      (selfTest (K₀ (y₀ b))) ↔
      g ∈ (S b.1).integral :=
  ((A.level b.1 g).trans ((B b.1).branchLoops_integral δ b.2 M e (A.point b.1 g))).symm

variable {C : Over (geometricCurve X).left}
  {a : Parameter (geometricCurve X) C (test (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k)))}
  {V : Over (geometricCurve X).left} [m : ModObj U.X V]
  {χ : V ⟶ C} {h : HiggsPair.Invariant U χ} {P : HiggsFiber (geometricCurve X) a χ h}
  (W : V.left.Opens) (q : ClosedFrames (geometricCurve X) (geometricCoordinates X δ) a χ h P)
  (R : ∀ x, (O x).orbits.GeometricTest)

local notation "r₀" => fun y : X₀ => referenceField (k := K₀ y) P (d := d₀ y) (q y)

/-- The local test to verify in the given integral frames. -/
def Tests : Prop := ∀ (b : Branch n) (g : G b.1),
  (R b.1).keep (QuotientGroup.mk g) ↔ (fixedDatum (r₀ (y₀ b)) W).IntegralOrbit (A.loops e b g)

variable {W q R} (ht : A.Tests e W q R)

/-- Read a chart at a geometric point using a specified branch above it. -/
def chartAt (b : Branch n) (y : X₀) (hy : y₀ b = y) :
    ClosedDiscChart Y₀ γ₀ a χ h P y (q y) W (S b.1).integral (R b.1).keep := by
  subst y
  letI := closedDiscField Y₀ (y₀ b)
  exact ⟨A.loops e b, A.loops_integral e b, ht b⟩

/-- Assemble the charts by the inverse of the cyclic enumeration. -/
def charts : DiscBranchCharts Y₀ γ₀ a χ h P W q n O R where
  index := (y₀).symm
  chart y := A.chartAt e ht ((y₀).symm y) y ((y₀).apply_symm_apply y)

theorem index (y : X₀) : y₀ ((A.charts e ht).index y) = y := (y₀).apply_symm_apply y

variable {L : CommGroupScheme C.left}
  (E : StabilizerEvaluation (G := U) m χ L.toGrp)
  (c : (baseChange (family (geometricCurve X)
    (test (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k)))).hom).obj
      (familyGroup X H.toGrp (GeometricPicard.test k)) ≅
        (Langlands.Ngo.Hitchin.centralizer (geometricCurve X) L a).toGrp)
local notation "v₀" => fun y : X₀ => fixedCentralizer E (r₀ y) W

/-- The preimages of the reference centralizer homomorphisms are precisely the
original disc inclusions after extending the discs. -/
def Intertwines (W : V.left.Opens) (q : ClosedFrames Y₀ γ₀ a χ h P) : Prop :=
  ∀ b : Branch n, (baseChange ((B b.1).discProjection δ b.2)).map (A.incl b.1) ≫
    ((B b.1).branchModel δ b.2 M e).hom =
    ((B b.1).branchModel δ b.2 H.toGrp c).hom ≫
      (fixedCentralizer E (referenceField (k := K₀ (y₀ b)) P (d := d₀ (y₀ b)) (q (y₀ b))) W).hom

variable (hc : A.Intertwines e E c W q)

include hc in
theorem translate_chartAt (b : Branch n) (y : X₀) (hy : y₀ b = y) (j : J b.1) :
    (A.chartAt e ht b y hy).translateSection E (T.sectionAt c b y hy j) =
      (O b.1).orbits.embed j := by
  subst y
  let := closedDiscField Y₀ (y₀ b)
  apply (A.chartAt e ht b (y₀ b) rfl).toLoops.injective
  rw [ClosedDiscChart.toLoops_translateSection, referenceLoop_eq_comp]
  change (B b.1).branchLoops δ b.2 H.toGrp c (T.point b.1 j) ≫ (v₀ (y₀ b)).hom.hom.hom =
    (B b.1).branchLoops δ b.2 M e (A.point b.1 ((O b.1).orbits.embed j))
  rw [A.embed]
  exact ((B b.1).branchLoops_map δ b.2 H.toGrp c M e _ _ (hc b) _).symm

include hc in
theorem translation_eq (b : Branch n) (y : X₀) (hy : y₀ b = y) :
    ((A.chartAt e ht b y hy).translateSection E).comp (T.sectionAt c b y hy).toMonoidHom =
      (O b.1).orbits.embed :=
  MonoidHom.ext (A.translate_chartAt e ht E c hc b y hy)

set_option maxHeartbeats 450000 in
include hc in
theorem embeddingAt_eq (y : X₀) :
    T.embeddingAt E (A.charts e ht) (A.index e ht) c y =
      (O ((A.charts e ht).index y).1).orbits.embed :=
  A.translation_eq e ht E c hc ((A.charts e ht).index y) y (A.index e ht y)

end Ambient
end Langlands.Endoscopy.Weighted.CurveFrame.OrbitCoordinates
