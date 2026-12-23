import Langlands.Stabilization.Local.WeilLocalization
import Langlands.ClassFieldTheory.Global.ArchimedeanLocalWeilMap

/-! # Archimedean localization of two-term Weil cohomology -/

noncomputable section
namespace Langlands.Stabilization.Local.ArchimedeanWeil

open NumberField ClassFieldTheory.Global Weil.Archimedean WeilLocalization

universe u v w

/-- A retraction over the Galois group of the splitting field, and
surjectivity of localization for all two-term coefficients at this level. -/
def Splits {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
    {Ω : Type u} [Field Ω] [Algebra F Ω] {h : FundamentalClass.Restriction c}
    (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω)
    {L : Type} [Group L] [TopologicalSpace L] (j : L →ₜ* S.WeilGroup) : Prop :=
  (∃ r : S.WeilGroup →ₜ* L, (∀ b, r (j b) = b) ∧
    ∀ g, projection S E (j (r g)) = projection S E g) ∧
  ∀ {A : Type v} [CommGroup A] [TopologicalSpace A] {B : Type w} [CommGroup B]
    (D : Terms (E ≃ₐ[F] E) A B),
    Function.Surjective (localize j (D := D) (q := projection S E))

/-- The archimedean splitting fields in X.9 are trivial at a complex
embedding and quadratic with complex completion at a real embedding. -/
def Statement : Prop :=
  ∀ {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
    {Ω : Type u} [Field Ω] [Algebra F Ω] {h : FundamentalClass.Restriction c}
    (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω) (φ : F →+* ℂ),
    ((Module.finrank F E = 1) → ∀ j : ComplexWeil →ₜ* S.WeilGroup,
      S.IsComplexLocalWeilMap φ j → Splits.{u,v,w} S E j) ∧
    (∀ [Algebra.IsQuadraticExtension F E],
      (∀ ψ : E →+* ℂ, ψ.comp (algebraMap F E) = φ → ¬ ComplexEmbedding.IsReal ψ) →
      ∀ j : RealWeil →ₜ* S.WeilGroup,
        S.IsRealLocalWeilMap φ j → Splits.{u,v,w} S E j)

end Langlands.Stabilization.Local.ArchimedeanWeil
