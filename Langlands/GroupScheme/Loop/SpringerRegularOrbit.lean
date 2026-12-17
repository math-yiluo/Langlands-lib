import Langlands.GroupScheme.Loop.SpringerFrames
import Langlands.GroupScheme.Loop.SpringerPicardAction
import Langlands.GroupScheme.Loop.PicardOrbit

/-! # The regular orbit of the reference point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop.SpringerDatum

open FppfTorsor TwistBaseChange

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {J G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
  (D : SpringerDatum G)

/-- The full orbit of the reference point is regular. -/
def ReferenceRegular : Prop :=
  ∀ {W : Over (Spec (CommRingCat.of (PowerSeries k)))} (g : W ⟶ G.X),
    Set.range (g • (toUnit W ≫ D.gamma)).left ⊆ D.regular

/-- All regular sections admit reference frames fppf locally on the disc. -/
def LocalFrames : Prop :=
  ∀ {R : CommAlgCat.{u} k} {x : Framed G R} (s : D.Sections x),
    s.LiesIn D.regular → s.HasLocalReferenceFrame

variable [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

local instance orbitAction {S T : Scheme.{u}} {H : GroupScheme S}
    {b : T ⟶ S} {Y : Over S} [ModObj H.X Y] :
    ModObj ((baseChange b).obj H).X ((Over.pullback b).obj Y) :=
  TwistBaseChange.action b H Y

private def orbitPoint (A : CommAlgCat.{u} k) :
    𝟙_ _ ⟶ (Over.pullback (discSpec A).hom).obj D.V :=
  (point (discSpec A).hom D.V _).symm (toUnit _ ≫ D.gamma)

private def orbitMap (A : CommAlgCat.{u} k) :
    (trivial (discGroup G A)).SectionMap D.V where
  hom := (𝟙 (discGroup G A).X) • (toUnit _ ≫ D.orbitPoint A)
  equivariant g x := by
    change _ ⟶ (discGroup G A).X at x
    change (g * x) ≫ ((𝟙 (discGroup G A).X) • (toUnit _ ≫ D.orbitPoint A)) =
      g • (x ≫ ((𝟙 (discGroup G A).X) • (toUnit _ ≫ D.orbitPoint A)))
    rw [ModObj.comp_smul, ModObj.comp_smul, Category.comp_id, Category.comp_id,
      comp_toUnit_assoc, comp_toUnit_assoc, mul_smul]

private theorem orbitMap_value {W : Over (discSpec A).left} (g : W ⟶ (discGroup G A).X) :
    SectionMap.value (D.orbitMap A) g =
      point (discSpec A).hom G.X W g • (toUnit _ ≫ D.gamma) := by
  change point (discSpec A).hom D.V W (g ≫ ((𝟙 (discGroup G A).X) •
    (toUnit _ ≫ D.orbitPoint A))) = _
  rw [ModObj.comp_smul, Category.comp_id, point_smul (discSpec A).hom G D.V,
    comp_toUnit_assoc, orbitPoint,
    (Over.mapPullbackAdj (discSpec A).hom).homEquiv_naturality_left_symm,
    Equiv.apply_symm_apply, comp_toUnit_assoc]

/-- The Springer section on the trivial torsor given by the reference orbit. -/
def unitSection (A : CommAlgCat.{u} k) : D.Sections (ofLoop G (1 : (loop G).obj A)) := by
  refine ⟨D.orbitMap A, ?_⟩
  change SectionMap.value (D.orbitMap A) ((loopEquiv G A).symm 1) = _
  rw [map_one, D.orbitMap_value]
  change baseChangePointsEquiv (discSpec A).hom G _ 1 • _ = _
  rw [map_one, one_smul]

variable {D}

theorem unitSection_regular (hr : D.ReferenceRegular) (A : CommAlgCat.{u} k) :
    (D.unitSection A).LiesIn D.regular := by
  intro p
  have h := D.orbitMap_value (A := A) (𝟙 (discGroup G A).X)
  apply hr (point (discSpec A).hom G.X _ (𝟙 (discGroup G A).X))
  refine ⟨p, ?_⟩
  rw [← h, SectionMap.value_left, Over.id_left, Category.id_comp]
  rfl

/-- The trivial framed torsor with its regular section. -/
def regularUnit (hr : D.ReferenceRegular) (A : CommAlgCat.{u} k) :
    D.regularPart.toFunctor.obj A :=
  ⟨Picard.unit G A, _, D.unitSection A, rfl, unitSection_regular hr A⟩

namespace CentralizerFamily

variable {C : Over (Spec (CommRingCat.of (PowerSeries k)))} {χ : D.V ⟶ C}
    (F : D.CentralizerFamily J χ) [IsSeparated C.hom] [IsSeparated D.V.hom]
    [IsAffineHom G.X.hom] [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsCommMonObj J.X]
    (hr : D.ReferenceRegular)

/-- The orbit map from the group of framed torsors to the regular part. -/
def regularOrbit (A : CommAlgCat.{u} k) (p : Grassmannian J A) :
    D.regularPart.toFunctor.obj A :=
  ((F.functorAction D.regular).action A).smul p (regularUnit hr A)

theorem regularOrbit_val (p : Grassmannian J A) :
    (F.regularOrbit hr A p).val = extendClass twistedTorsorStatement F.hom A p :=
  Picard.act_unit_val twistedTorsorStatement (stable F.hom_fixes F.hom_extends D.regular A)
    p (regularUnit hr A) rfl

variable (H : OrbitFrameTorsorStatement.{u}) (hθ : IsOrbitStabilizer F.hom D.gamma)
    (hf : D.LocalFrames)

include H hθ hf in
theorem regularOrbit_bijective (A : CommAlgCat.{u} k) :
    Function.Bijective (F.regularOrbit hr A) := by
  rw [Function.bijective_iff_existsUnique]
  rintro ⟨_, x, s, rfl, hs⟩
  obtain ⟨q, hq, hu⟩ := s.unique_reduction H hθ (hf s hs)
  refine ⟨Quotient.mk _ q, ?_, ?_⟩
  · apply Subtype.ext
    exact (F.regularOrbit_val hr _).trans (extendClass_eq twistedTorsorStatement F.hom hq)
  · intro p
    induction p using Quotient.inductionOn with
    | _ p =>
      intro hp
      apply Quotient.sound
      apply hu
      apply (Picard.act_unit_iff twistedTorsorStatement
        (stable F.hom_fixes F.hom_extends D.regular A) p (regularUnit hr A) rfl x).mp
      exact congrArg Subtype.val hp

/-- The reference section trivializes the regular torsor under the
framed stabilizer functor. -/
def regularOrbitIso (H : OrbitFrameTorsorStatement.{u})
    (hθ : IsOrbitStabilizer F.hom D.gamma) (hf : D.LocalFrames) :
    grassmannian J ≅ D.regularPart.toFunctor :=
  NatIso.ofComponents
    (fun A => (Equiv.ofBijective _ (F.regularOrbit_bijective hr H hθ hf A)).toIso) (by
      intro A B f
      ext p
      apply Subtype.ext
      change (F.regularOrbit hr B (mapGrassmannian J f p)).val =
        mapGrassmannian G f (F.regularOrbit hr A p).val
      exact (F.regularOrbit_val hr _).trans
        ((extendClass_natural twistedTorsorStatement F.hom f p).trans
          (congrArg (mapGrassmannian G f) (F.regularOrbit_val hr p).symm)))

theorem regularOrbit_mul (p q : (Picard.functorOfTwists twistedTorsorStatement J).obj A) :
    F.regularOrbit hr A (p * q) =
      ((F.functorAction D.regular).action A).smul p (F.regularOrbit hr A q) :=
  ((F.functorAction D.regular).action A).mul_smul p q (regularUnit hr A)

end CentralizerFamily
end Langlands.GroupScheme.Loop.SpringerDatum
