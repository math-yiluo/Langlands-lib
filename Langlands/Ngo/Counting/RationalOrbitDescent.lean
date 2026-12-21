import Langlands.Ngo.Counting.ModelPointAction
import Langlands.Ngo.Counting.RationalTwistedCosets

/-! # The rational orbit inside a translated geometric Springer locus -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting
universe u

section
variable {R F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  {G : GroupScheme (Spec (CommRingCat.of F))} (N : IntegralModel R F G)
  {V : Over (Spec (CommRingCat.of R))} (α : SchemeAction N.group V)
  (A E : Type u) [CommRing A] [Field E] [Algebra R A] [Algebra A E] [Algebra F E]
  [Algebra R E]

/-- The extension condition on the projected inverse in the model coordinates. -/
def modelOrbitTest (x : 𝟙_ _ ⟶ V) (g : rationalPoints (baseChanged F E G)) : Prop :=
  ExtendsTranslate α x (modelPuncture (Spec.algebraMap R A) (Spec.algebraMap A E))
    ((baseChangeCoeffEquiv F E G g⁻¹).left ≫ N.genericIso.inv.hom.hom.left ≫
      pullback.fst N.group.X.hom (Spec.algebraMap R F))

/-- The descended point, its stabilizer and its unit cosets for every trivialization. -/
def RationalOrbitComparison [IsScalarTower R F E] (τ : E ≃ₐ[F] E) : Prop :=
  letI := modelPointAction N α
  letI := extendedPointAction N α E
  let i := rationalExtend F E G
  let j := IsScalarTower.toAlgHom R F E
  ∀ (x : 𝟙_ _ ⟶ V) (z g : rationalPoints (baseChanged F E G)),
    z • modelSection x E = modelSection x E → z * rationalConjugate F E G τ g = g →
    ∃ y : RingPoint R V F, y.changeRing j = g⁻¹ • modelSection x E ∧
      (∀ y' : RingPoint R V F, y'.changeRing j = g⁻¹ • modelSection x E → y' = y) ∧
      (∀ h, h ∈ MulAction.stabilizer (rationalPoints G) y ↔
        g * i h * g⁻¹ ∈ MulAction.stabilizer _ (modelSection x E)) ∧
      (∀ h, modelOrbitTest N α A E x (g * i h) ↔ h⁻¹ • y ∈ integralLocus R V F) ∧
      translatedLocus i N.integralPoints g (modelOrbitTest N α A E x) =
        TwistedCoset.locus N.integralPoints y (integralLocus R V F)

end

/-- Rational orbit comparison over a valued extension whose automorphism
preserves integers and has precisely the base field as its fixed field. -/
def RationalOrbitDescentStatement : Prop :=
  ∀ (F E : Type u) [Field F] [ValuativeRel F] [Field E] [Algebra F E] [ValuativeRel E]
    [ValuativeExtension F E] (τ : E ≃ₐ[F] E),
    (∀ z : E, τ z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[E] E)) →
    (∀ z : E, τ z = z → z ∈ Set.range (algebraMap F E)) →
    ∀ {G : GroupScheme (Spec (CommRingCat.of F))} (N : IntegralModel ↥𝒪[F] F G)
      {V : Over (Spec (CommRingCat.of ↥𝒪[F]))} [IsSeparated V.hom] (α : SchemeAction N.group V),
      letI : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E) := by
        constructor
        intro x y
        change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
          ValuativeRel.valuation E (algebraMap F E x) ≤ ValuativeRel.valuation E (algebraMap F E y)
        simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]
      RationalOrbitComparison N α ↥𝒪[E] E τ

end Langlands.Ngo.Counting
