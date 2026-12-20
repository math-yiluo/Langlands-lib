import Langlands.Global.AdelicGroupPoints
import Langlands.Shimura.PEL.HarrisKottwitzAdelicConjugateClasses

/-! # Rational and adelic classes in a geometric conjugacy class -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Elliptic

variable (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))

/-- Rational sections of the structure morphism. -/
abbrev SectionPoints := 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X

/-- Pullback of sections to the spectrum of an algebra. -/
def extendSection (A : Type u) [CommRing A] [Algebra F A] :
    SectionPoints F G →* G.affinePoints (CommAlgCat.of F A) where
  toFun x := toUnit _ ≫ x
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

/-- Geometric conjugacy classes of the group, over a fixed algebraic closure. -/
abbrev GeometricClass := ConjClasses (G.affinePoints (CommAlgCat.of F (AlgebraicClosure F)))

/-- The base change of the full adele ring to the algebraic closure. -/
abbrev GeometricAdeles := Adeles F ⊗[F] AlgebraicClosure F

/-- Extend conjugacy classes from the adeles to the geometric adeles. -/
def fromAdeles : ConjClasses (AdelicGroupPoints F G) →
    ConjClasses (G.affinePoints (CommAlgCat.of F (GeometricAdeles F))) :=
  ConjClasses.map (G.affinePointMap (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft : Adeles F →ₐ[F] GeometricAdeles F)))

/-- Extend conjugacy classes from the algebraic closure to the geometric adeles. -/
def fromClosure : GeometricClass F G →
    ConjClasses (G.affinePoints (CommAlgCat.of F (GeometricAdeles F))) :=
  ConjClasses.map (G.affinePointMap (CommAlgCat.ofHom
    (Algebra.TensorProduct.includeRight : AlgebraicClosure F →ₐ[F] GeometricAdeles F)))

/-- Rational conjugacy classes with geometric class `z`. -/
abbrev RationalClasses (z : GeometricClass F G) :=
  {c : ConjClasses (SectionPoints F G) //
    ConjClasses.map (extendSection F G (AlgebraicClosure F)) c = z}

/-- Adelic conjugacy classes with geometric adelic class induced by `z`. -/
abbrev AdelicClasses (z : GeometricClass F G) :=
  {a : ConjClasses (AdelicGroupPoints F G) // fromAdeles F G a = fromClosure F G z}

/-- Localization of rational conjugacy classes along the diagonal embedding. -/
def localize (z : GeometricClass F G) (c : RationalClasses F G z) : AdelicClasses F G z :=
  ⟨ConjClasses.map (extendSection F G (Adeles F)) c.val, by
    refine Eq.trans ?_ (congrArg (fromClosure F G) c.property)
    obtain ⟨x, hx⟩ := c.val.exists_rep
    rw [← hx]
    change ConjClasses.mk (G.affinePointMap _ (toUnit _ ≫ x)) =
      ConjClasses.mk (G.affinePointMap _ (toUnit _ ≫ x))
    simp only [GroupScheme.affinePointMap_apply, comp_toUnit_assoc]⟩

/-- The rational class of a section in the fibre of `z`. -/
def rationalClass (z : GeometricClass F G) (x : SectionPoints F G)
    (hx : ConjClasses.mk (extendSection F G (AlgebraicClosure F) x) = z) :
    RationalClasses F G z := ⟨ConjClasses.mk x, hx⟩

/-- The rational classes over the adelic class of a rational section correspond to the
relative Hasse kernel of the centralizer inclusion, as in Kottwitz (9.6.2). -/
def AdelicFibreStatement (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsSeparated G.X.hom] [QuasiCompact G.X.hom]
    (z : GeometricClass F G) (x : SectionPoints F G)
    (hx : ConjClasses.mk (extendSection F G (AlgebraicClosure F) x) = z)
    (I : GroupScheme (Spec (CommRingCat.of F))) (i : I ⟶ G)
    (_hi : (G.pointCentralizer x).IsRepresentedBy i)
    [Smooth I.X.hom] [GeometricallyConnected I.X.hom] : Prop :=
  Nonempty ({c : RationalClasses F G z //
    localize F G z c = localize F G z (rationalClass F G z x hx)} ≃
      NumberFieldHasseKernel.Relative (F := F) i)

end Langlands.Stabilization.Elliptic
