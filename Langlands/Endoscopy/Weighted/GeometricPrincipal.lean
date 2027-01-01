import Langlands.Endoscopy.Weighted.GeometricBranchSections
import Langlands.Endoscopy.Weighted.CurveOrbitCoordinates

/-! # Principal adeles as rational sections on the geometric curve -/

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

namespace Langlands.Endoscopy.Weighted.CurveFrame
open LangSubgroup LangSubgroup.IndexedOrbits

section
variable {A M N : Type*} [Group A] [Group M] [Group N] (r : N →* M) (E : A ≃* M)
  (hr : Function.Injective r)

private def readRange : (r.range.comap E.toMonoidHom) ≃* N :=
  (MulEquiv.ofBijective (E.toMonoidHom.subgroupComap r.range)
    ⟨MonoidHom.subgroupComap_injective _ _ E.injective,
     MonoidHom.subgroupComap_surjective _ _ E.surjective⟩).trans (MonoidHom.ofInjective hr).symm

private theorem readRange_apply (a : r.range.comap E.toMonoidHom) :
    r (readRange r E hr a) = E a.val :=
  MonoidHom.apply_ofInjective_symm hr (E.toMonoidHom.subgroupComap r.range a)
end

variable {k : Type u} [Field k] [Finite k] (X : Over (Spec (.of k)))
  [SmoothOfRelativeDimension 1 X.hom] (δ : ∀ x : Places X, Coordinate X x.val)
  {n : Places X → ℕ} (B : ∀ x, BranchChoice X x (n x)) (H : CommGroupScheme X.left)
  {G : Places X → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
  {J : Places X → Type u} [∀ i, CommGroup (J i)] {I : Places X → Type t}
  {Y : Places X → Type w} [∀ i, AddCommGroup (Y i)]
  (O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i))

variable {X δ B H O} [IsSeparated X.hom]

/-- The closed point of the geometric curve indexed by a cyclic branch. -/
def branchPoint (B : ∀ x, BranchChoice X x (n x)) : Branch n ≃ BranchSplitting.Closed (geom X) :=
  branchEnumeration X (fun x => (B x).orderedEmbeddings)

theorem branchPoint_apply (B : ∀ x, BranchChoice X x (n x)) (x : Places X) (i : Fin (n x+1)) :
    branchPoint B ⟨x,i⟩ = (B x).point i := rfl

namespace OrbitCoordinates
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

/-- View a local centralizer element as a section at the specified geometric point. -/
def sectionAt (b : Branch n) (y : X₀) (hy : branchPoint B b = y) :
    J b.1 ≃* ((F₀).puncture y ⟶ K.X) := by
  subst y
  exact (T.point b.1).trans ((B b.1).branchSections δ b.2 H.toGrp e)

theorem sectionAt_integral (b : Branch n) (y : X₀) (hy : branchPoint B b = y) (a : J b.1) :
    T.point b.1 a ∈ Loop.integral (discGroup X δ b.1 H.toGrp) (B b.1).coeff ↔
      ∃ d : (F₀).disc y ⟶ K.X, (F₀).incl y ≫ d = T.sectionAt e b y hy a := by
  subst y
  exact (B b.1).branchSections_integral δ b.2 H.toGrp e (T.point b.1 a)

variable [IsAffineHom H.X.hom] [Smooth (familyGroup X H.toGrp (GeometricPicard.test k)).X.hom]
local notation "P₀" => principal X δ T.coordinates

include e B in
private theorem rational_injective : Function.Injective (rationalAdeles X δ H₀) := by
  intro p q hpq
  apply (liftRational Y₀ e).injective
  apply closedDiagram.diagonal_injective Y₀ γ₀ K
  funext y
  obtain ⟨⟨x,i⟩,rfl⟩ := (branchPoint B).surjective y
  change (F₀).field ((B x).point i) ≫ liftRational Y₀ e p =
    (F₀).field ((B x).point i) ≫ liftRational Y₀ e q
  have h : branch X δ x ≫ p = branch X δ x ≫ q := congrArg (fun z => z.val x) hpq
  rw [← (B x).branchSections_rational δ i H.toGrp e,
    ← (B x).branchSections_rational δ i H.toGrp e,h]

/-- Recover the geometric rational section represented by a principal tuple. -/
def principalEquiv : P₀ ≃* (genericTest Y₀ ⟶ K.X) :=
  (readRange (rationalAdeles X δ H₀) T.coordinates.equiv
    (rational_injective (B := B) e)).trans (liftRational Y₀ e)

theorem principalEquiv_apply (a : P₀) (b : Branch n) (y : X₀) (hy : branchPoint B b = y) :
    T.sectionAt e b y hy (a.val b.1 b.2) = (F₀).field y ≫ T.principalEquiv e a := by
  subst y
  rcases b with ⟨x,i⟩
  let p := readRange (rationalAdeles X δ H₀) T.coordinates.equiv (rational_injective (B := B) e) a
  have hp : rationalAdeles X δ H₀ p = T.coordinates.equiv a.val := readRange_apply _ _ _ _
  have hx : branch X δ x ≫ p = T.atPlace x (a.val x) := congrArg (fun z => z.val x) hp
  change (B x).branchSections δ i H.toGrp e (T.point x (a.val x i)) =
    (F₀).field ((B x).point i) ≫ liftRational Y₀ e p
  rw [← (B x).branchSections_rational δ i H.toGrp e,hx,T.chart_atPlace]

end OrbitCoordinates
end Langlands.Endoscopy.Weighted.CurveFrame
