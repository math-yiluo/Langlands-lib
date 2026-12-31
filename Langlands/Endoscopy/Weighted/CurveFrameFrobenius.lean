import Langlands.Endoscopy.Weighted.AdelicFrameChange
import Langlands.Endoscopy.Weighted.CurveFramePresentation

/-! # Coefficient actions on the geometric curve and its adelic class map -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.GaloisPoint
open Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

namespace Langlands.Endoscopy.Weighted.CurveFrame
open FrameDiagram

variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  (τ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)

/-- Change only the geometric coefficients, keeping the map to the curve. -/
abbrev onCurve : family X (GeometricPicard.test k) ⟶ family X (GeometricPicard.test k) :=
  (Over.pullback X.hom).map ((algSpec (.of k)).map (CommAlgCat.isoMk τ).hom.op)

instance onCurve_isIso : IsIso (onCurve X τ).left := by
  unfold onCurve
  infer_instance

variable [IsIntegral (geom X)] [NoetherianSpace (geom X)]

/-- The action at the generic point, by factorization through its local scheme. -/
def onGeneric : (Over.map (onCurve X τ).left).obj (generic X) ⟶ generic X := by
  apply stalkLift _ (genericPoint (geom X))
  intro t
  change (onCurve X τ).left ((generic X).hom t) = _
  have h : (generic X).hom t = genericPoint (geom X) := by
    have ht : (generic X).hom t ∈ Set.range ((geom X).fromSpecStalk (genericPoint (geom X))) :=
      ⟨t,rfl⟩
    rw [Scheme.range_fromSpecStalk] at ht
    exact (Specializes.antisymm ht (genericPoint_specializes _)).eq
  rw [h]
  exact genericPoint_eq_of_isOpenImmersion (X := geom X) (Y := geom X) (onCurve X τ).left

variable [PerfectField k] [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  (δ : ∀ x : Places X, Coordinate X x.val)

/-- Act on the coefficients of the disc and puncture series at every place. -/
def change : Change (frames X δ) (onCurve X τ) where
  generic := onGeneric X τ
  disc x := Over.homMk (Loop.discSpecMap (atPointMap X (CommAlgCat.isoMk τ).hom x.val)).left
    (discMap_naturality X (CommAlgCat.isoMk τ).hom x.val (δ x))
  puncture x := Over.homMk (Loop.puncturedSpecMap (atPointMap X (CommAlgCat.isoMk τ).hom x.val)).left
    (by
      let g := (CommAlgCat.isoMk τ).hom
      let b := atPointMap X g x.val
      change (Loop.puncturedSpecMap b).left ≫ (Loop.puncture _).left ≫ discMap X x.val (coeffs k) (δ x) =
        ((Loop.puncture _).left ≫ discMap X x.val (coeffs k) (δ x)) ≫ curveMap X g
      rw [← Loop.puncture_naturality_assoc,discMap_naturality,Category.assoc])
  field x := by
    apply Over.OverMorphism.ext
    apply (cancel_mono ((geom X).fromSpecStalk (genericPoint (geom X)))).mp
    exact (Over.w _).trans (Over.w _).symm
  incl x := Over.OverMorphism.ext (Loop.puncture_naturality _)

variable (G : GroupScheme X.left)
local notation "H₀" => familyGroup X G (GeometricPicard.test k)
local notation "L₀" => frames X δ

/-- Coefficient action on the restricted product. -/
def act : (L₀).adelic H₀ →* (L₀).adelic H₀ := (change X τ δ).adeles G

theorem act_at (a : (L₀).adelic H₀) (x : Places X) :
    (act X τ δ G a).val x = Change.scalar G ((change X τ δ).puncture x) (a.val x) := rfl

theorem act_rational [LocallyOfFiniteType (H₀).X.hom] (p : generic X ⟶ (H₀).X) :
    act X τ δ G (rationalAdeles X δ H₀ p) =
      rationalAdeles X δ H₀ (Change.scalar G (change X τ δ).generic p) := by
  apply Subtype.ext
  funext x
  exact (Change.scalar_comp G _ _ _ ((change X τ δ).field x) p).symm

theorem act_integral (q : ∀ x, disc X δ x ⟶ (H₀).X) :
    act X τ δ G (integralAdeles X δ H₀ q) =
      integralAdeles X δ H₀ (fun x => Change.scalar G ((change X τ δ).disc x) (q x)) := by
  apply Subtype.ext
  funext x
  exact (Change.scalar_comp G _ _ _ ((change X τ δ).incl x) (q x)).symm

variable {J : CommGroupScheme X.left} (P : UnframedPicardRepresentation X J)
  [Smooth (familyGroup X J.toGrp (GeometricPicard.test k)).X.hom]
  [IsAffineHom (familyGroup X J.toGrp (GeometricPicard.test k)).X.hom]

local notation "A₀" => FrameDiagram.adelic (frames X δ) (familyGroup X J.toGrp (GeometricPicard.test k))

/-- The transition projection intertwines geometric Frobenius. -/
theorem classMap_frobenius [Finite k] (a : A₀) :
    classMap X δ P (act X (FiniteField.geometricFrobenius k (AlgebraicClosure k)) δ J.toGrp a) =
      geometricFrobeniusOnPoints k P.group.toGrp (classMap X δ P a) := by
  let φ := FiniteField.geometricFrobenius k (AlgebraicClosure k)
  obtain ⟨F,h⟩ := glue X δ (H := familyGroup X J.toGrp (GeometricPicard.test k)) a.val a.property
  rw [classMap_eq X δ P (a := a) h]
  exact (classMap_eq X δ P ((change X φ δ).realizes F (a := a) h)).trans
    (GeometricPicard.point_frobenius P F)

end Langlands.Endoscopy.Weighted.CurveFrame
