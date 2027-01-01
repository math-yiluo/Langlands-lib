import Langlands.Endoscopy.Weighted.GeometricPrincipal
import Langlands.Endoscopy.Weighted.DiscBranchEmbedding
import Langlands.Endoscopy.Weighted.DiscBranchClasses

/-! # Reading principal translations from the individual centralizer maps -/

noncomputable section
universe u t w
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open Langlands.Ngo.Hitchin.DiscProduct
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 160000
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped Langlands.Ngo.Hitchin.HiggsPair

namespace Langlands.Endoscopy.Weighted.CurveFrame.OrbitCoordinates
open LangSubgroup LangSubgroup.IndexedOrbits

variable {k : Type u} [Field k] [Finite k] (X : Over (Spec (.of k)))
  [SmoothOfRelativeDimension 1 X.hom] (δ : ∀ x : Places X, Coordinate X x.val)
  {n : Places X → ℕ} (B : ∀ x, BranchChoice X x (n x)) (H : CommGroupScheme X.left)
  {G : Places X → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
  {J : Places X → Type u} [∀ i, CommGroup (J i)] {I : Places X → Type t}
  {Y : Places X → Type w} [∀ i, AddCommGroup (Y i)]
  (O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i))

variable {X δ B H O} [IsSeparated X.hom]
variable [IsIntegral (geom X)] [NoetherianSpace (geom X)]
  (T : OrbitCoordinates X δ B H O)
  {K : GroupScheme (curve (geometricCurve X) (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k)))}
  (e : (baseChange (family (geometricCurve X)
    (test (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k)))).hom).obj
      (familyGroup X H.toGrp (GeometricPicard.test k)) ≅ K)

local notation "Ω₀" => AlgebraicClosure k
local notation "A₀" => CommAlgCat.of Ω₀ Ω₀
local notation "Y₀" => geometricCurve X
local notation "f₀" => Over.hom (family Y₀ (test A₀))
local notation "t₀" => fieldMap (k := k) Ω₀
local notation "γ₀" => geometricCoordinates X δ
local notation "H₀" => familyGroup X H.toGrp (GeometricPicard.test k)
private local instance integralCurve : IsIntegral (geometricCurve X).left :=
  inferInstanceAs (IsIntegral (geom X))
private local instance noetherianCurve : NoetherianSpace (geometricCurve X).left :=
  inferInstanceAs (NoetherianSpace (geom X))
private local instance smoothCurve : SmoothOfRelativeDimension 1 (geometricCurve X).hom :=
  inferInstanceAs (SmoothOfRelativeDimension 1 (Limits.pullback.fst t₀ X.hom))
private local instance separatedCurve : IsSeparated (geometricCurve X).hom :=
  inferInstanceAs (IsSeparated (Limits.pullback.fst t₀ X.hom))
local notation "F₀" => closedDiagram Y₀ γ₀

local notation "X₀" => BranchSplitting.Closed (geom X)
variable [IsAffineHom H.X.hom] [Smooth (familyGroup X H.toGrp (GeometricPicard.test k)).X.hom]
  (A : FrobeniusCentralizer (cycleFamily n O).center)
  (ha : A.principal = principal X δ T.coordinates)

/-- The acting principal group on the truncation, in rational section coordinates. -/
def actingPrincipal : A.Principal ≃* (genericTest Y₀ ⟶ K.X) :=
  (Subgroup.subgroupOfEquivOfLe A.principal_le).trans
    ((MulEquiv.subgroupCongr ha).trans (T.principalEquiv e))

theorem actingPrincipal_apply (j : A.Principal) (b : Branch n) (y : X₀) (hy : branchPoint B b = y) :
    T.sectionAt e b y hy (j.val.val b.1 b.2) = (F₀).field y ≫ T.actingPrincipal e A ha j :=
  T.principalEquiv_apply e ((MulEquiv.subgroupCongr ha)
    (Subgroup.subgroupOfEquivOfLe A.principal_le j)) b y hy

variable {C : Over (geometricCurve X).left}
  {a : Parameter (geometricCurve X) C (test (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k)))}
  {L : CommGroupScheme C.left}
  [IsAffineHom L.X.hom] [Flat L.X.hom] [LocallyOfFinitePresentation L.X.hom]
  {U : GroupScheme (geometricCurve X).left} {V : Over (geometricCurve X).left} [m : ModObj U.X V]
  {χ : V ⟶ C} {h : HiggsPair.Invariant U χ} {P : HiggsFiber (geometricCurve X) a χ h}
  (E : StabilizerEvaluation (G := U) m χ L.toGrp)
  [IsAffineHom U.X.hom] [Smooth U.X.hom]
  {W : V.left.Opens} {q : ClosedFrames (geometricCurve X) (geometricCoordinates X δ) a χ h P}
  {R : ∀ x, (O x).orbits.GeometricTest}
  (D : DiscBranchCharts (geometricCurve X) (geometricCoordinates X δ) a χ h P W q n O R)
  (hd : ∀ y, branchPoint B (D.index y) = y)
  (c : (baseChange (family (geometricCurve X)
    (test (CommAlgCat.of (AlgebraicClosure k) (AlgebraicClosure k)))).hom).obj
      (familyGroup X H.toGrp (GeometricPicard.test k)) ≅
        (Langlands.Ngo.Hitchin.centralizer (geometricCurve X) L a).toGrp)

/-- The homomorphism from a local orbit centralizer obtained by restricting to a
geometric branch and translating in its disc chart. -/
def embeddingAt (y : X₀) : J (D.index y).1 →* G (D.index y).1 :=
  ((D.chart y).translateSection E).comp (T.sectionAt c (D.index y) y (hd y)).toMonoidHom

variable (hc : ∀ y, T.embeddingAt E D hd c y = (O (D.index y).1).orbits.embed)

include hc in
omit [IsAffineHom L.X.hom] [Flat L.X.hom] [IsAffineHom U.X.hom] [Smooth U.X.hom] in
theorem embed_actingPrincipal (j : A.Principal) :
    (cycleFamily n O).embed j.val.val = D.principalTranslation E (T.actingPrincipal c A ha j) := by
  apply FrameDiagram.atBranch_ext S n D.index
  intro y
  change (O (D.index y).1).orbits.embed (j.val.val (D.index y).1 (D.index y).2) =
    D.principalTranslation E (T.actingPrincipal c A ha j) (D.index y).1 (D.index y).2
  rw [← hc y, D.principalTranslation_apply E, ← T.actingPrincipal_apply c A ha j (D.index y) y (hd y)]
  rfl

include hc in
theorem matches_actingPrincipal (j : A.Principal) :
    D.MatchesPrincipal E j.val.val (T.actingPrincipal c A ha j) :=
  D.matchesPrincipal_of_embed E _ _ (T.embed_actingPrincipal A ha E D hd c hc j)

end Langlands.Endoscopy.Weighted.CurveFrame.OrbitCoordinates
