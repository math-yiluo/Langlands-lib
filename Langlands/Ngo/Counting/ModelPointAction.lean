import Langlands.Ngo.Counting.SpringerOrbitTransport
import Langlands.GroupScheme.IntegralModel.GenericPointGroup

/-! # Generic actions and the integrality test of an orbit on a model -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting
universe u v

section
variable {R : Type u} [CommRing R] {V : Over (Spec (CommRingCat.of R))}

/-- Evaluate a section of a model on a coefficient algebra. -/
def modelSection (x : 𝟙_ _ ⟶ V) (L : Type u) [CommRing L] [Algebra R L] :
    RingPoint R V L := toUnit (ringTest R L) ≫ x

/-- Points obtained by extension from the model over the base ring. -/
def integralLocus (R : Type u) [CommRing R] (V : Over (Spec (CommRingCat.of R)))
    (F : Type u) [Field F] [Algebra R F] : Set (RingPoint R V F) :=
  Set.range (RingPoint.changeRing (Algebra.ofId R F))

/-- The action induced on points by a homomorphism into the group of points. -/
@[instance_reducible] def modelActionVia {H : GroupScheme (Spec (CommRingCat.of R))}
    (α : SchemeAction H V) {B : Type v} [Group B] {L : Type u} [CommRing L] [Algebra R L]
    (i : B →* (ringTest R L ⟶ H.X)) : MulAction B (RingPoint R V L) where
  smul b y := α.act (i b) y
  one_smul y := by
    change α.act (i 1) y = y
    rw [map_one]
    exact α.act_one (show ringTest R L ⟶ V from y)
  mul_smul b c y := by
    change α.act (i (b * c)) y = _
    rw [map_mul]
    exact α.act_mul (i b) (i c) (show ringTest R L ⟶ V from y)

variable {F : Type u} [Field F] [IsDomain R] [Algebra R F] [IsFractionRing R F]
  {G : GroupScheme (Spec (CommRingCat.of F))} (N : IntegralModel R F G)
  (α : SchemeAction N.group V)

/-- Action of rational points through the generic fibre of the integral model. -/
@[instance_reducible] def modelPointAction : MulAction (rationalPoints G) (RingPoint R V F) :=
  modelActionVia α ((rationalCoeffEquiv F G).trans (N.genericPointMulEquiv F)).toMonoidHom

/-- Action on the same model in extension field coordinates. -/
@[instance_reducible] def extendedPointAction (E : Type u) [Field E] [Algebra F E]
    [Algebra R E] [IsScalarTower R F E] :
    MulAction (rationalPoints (baseChanged F E G)) (RingPoint R V E) :=
  modelActionVia α ((baseChangeCoeffEquiv F E G).trans (N.genericPointMulEquiv E)).toMonoidHom

end

/-- Extension of scalars and coefficient conjugation intertwine the actions.
Integral points preserve the integral locus and the Springer test for an
inverse translate is membership in the corresponding integral image. -/
def ModelPointActionStatement : Prop :=
  ∀ {R F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (N : IntegralModel R F G)
    {V : Over (Spec (CommRingCat.of R))} (α : SchemeAction N.group V),
    letI := modelPointAction N α
    (∀ k ∈ N.integralPoints, ∀ y ∈ integralLocus R V F, k • y ∈ integralLocus R V F) ∧
    ∀ (A E : Type u) [CommRing A] [Field E] [Algebra R A] [Algebra A E] [Algebra F E]
      [Algebra R E] [IsScalarTower R A E] [IsScalarTower R F E],
      letI := extendedPointAction N α E
      let i := rationalExtend F E G
      let j := IsScalarTower.toAlgHom R F E
      let b := IsScalarTower.toAlgHom R A E
      let project := fun g => (baseChangeCoeffEquiv F E G g).left ≫ N.genericIso.inv.hom.hom.left ≫
        pullback.fst N.group.X.hom (Spec.algebraMap R F)
      (∀ g (y : RingPoint R V F), (g • y).changeRing j = i g • y.changeRing j) ∧
      (∀ (τ : E ≃ₐ[F] E) g (y : RingPoint R V E),
        let t := τ.toAlgHom.restrictScalars R
        (g • y).changeRing t = rationalConjugate F E G τ g • y.changeRing t) ∧
      ∀ (x : 𝟙_ _ ⟶ V) g,
        ExtendsTranslate α x (modelPuncture (Spec.algebraMap R A) (Spec.algebraMap A E))
          (project g⁻¹) ↔ g⁻¹ • modelSection x E ∈ Set.range (RingPoint.changeRing b)

end Langlands.Ngo.Counting
