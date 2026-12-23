import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProductTrace
import Langlands.TraceFormula.AdelicHaarNormalization

/-! # Matrix coefficients of separated adelic tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe w

/-- Strong integration of a test in a Hilbert representation. -/
def Integrates {J : Type} [Group J] [MeasurableSpace J]
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (m : Measure J) (ρ : J →* (V →L[ℂ] V)) (f : J → ℂ) (B : V →L[ℂ] V) : Prop :=
  ∀ y, Integrable (fun g => f g • ρ g y) m ∧ B y = ∫ g, f g • ρ g y ∂m

section
variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {U : ∀ i, Subgroup (PlaceGroupPoints F G i)} {S : Finset (Place F)}

/-- Absorb the ratio of ambient to product Haar into the displayed factors.
The functions off the displayed set are unscaled subgroup indicators. -/
def SeparatedTest (N : AdelicHaarFactors F G U S) (T : Finset (Place F))
    (f : AdelicGroupPoints F G → ℂ) (u : ∀ i, PlaceGroupPoints F G i → ℂ) : Prop :=
  (∀ i ∉ T, ∀ k, u i k = if k ∈ U i then 1 else 0) ∧
  ∀ g, N.scalar • f g = if ∀ i ∉ T, atPlace F G i g ∈ U i then
    ∏ i ∈ T, u i (atPlace F G i g) else 0

end

/-- On a Hilbert restricted product of local actions, strong integration
of a separated test has the expected elementary coefficients. -/
def PureFactorsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {U : ∀ i, Subgroup (PlaceGroupPoints F G i)} {S : Finset (Place F)}
    (N : AdelicHaarFactors F G U S) (P : UnitaryFactors.{w} (AdelicGroupPoints F G) (Place F))
    (R : P.Product) (ρ : ∀ i, PlaceGroupPoints F G i →* (P.H i →L[ℂ] P.H i)),
    (∀ i g, P.π i g = ρ i (atPlace F G i g)) →
    (∃ E : Finset (Place F), ∀ i ∉ E, ∀ k ∈ U i, ρ i k (P.unit i) = P.unit i) →
    ∀ (T : Finset (Place F)) (f : AdelicGroupPoints F G → ℂ)
      (u : ∀ i, PlaceGroupPoints F G i → ℂ), SeparatedTest N T f u →
    ∀ (B : R.V →L[ℂ] R.V) (L : ∀ i, P.H i →L[ℂ] P.H i),
      Integrates Measure.haar R.ρ f B → (∀ i, Integrates (N.localMeasure i) (ρ i) (u i) (L i)) →
      R.Factors B L

end Langlands.Endoscopy.GlobalPacket.Exhaustion
