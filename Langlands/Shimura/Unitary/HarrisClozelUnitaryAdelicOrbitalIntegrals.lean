import Langlands.Shimura.Unitary.HarrisClozelUnitaryAdelicCentralizerConj
import Langlands.Shimura.Unitary.HarrisClozelUnitaryCentralizerVolumes

/-! # Orbital integrals at adelic conjugates in the unitary group

Let `p` be a principal point of the rational unitary group `G₀` of a division datum whose
coordinates are a regular twisted norm `a`, and `μC` a measure on its centralizer in the norm-one
adelic points `N₀`. For an adelic point `x'` whose coordinates are `x⁻¹ (1 ⊗ a) x`, the image of
`μC` under `unitaryCentralizerAdelicConj` is a measure on the centralizer of `x'` that does not
depend on `x`. The orbital integral at `x'` taken with it depends only on the conjugacy class of
`x'` under `N₀`, and for a principal point `x'` this measure is the image of `μC` under
`unitaryCentralizerConj`. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

open MeasureTheory MeasureTheory.Measure
open CategoryTheory AlgebraicGeometry NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Algebra Langlands.ClassFieldTheory.Global
open Langlands.JacquetLanglands Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra F A] [Algebra E A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  (hG₀ : D.rationalUnitaryGroupScheme.IsConnectedReductive)
  (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀
local notation "U𝔸" => (D.involution.baseChange (Adeles E)).unitary
local notation "ι₀" => unitaryNormOneEquiv D (isDivision_of_divisionRing D) hG₀
local notation "aE" => baseChangeUnit (Adeles E) (D.involution.twistedNorm δ)

/-- **Transported centralizer measure.** Let `p ∈ Γ₀` have coordinates the regular twisted norm
`a` (`hp`), and `x'` a norm-one adelic point with coordinates `x⁻¹ (1 ⊗ a) x` (`hx'`). The image
of a measure `μC` on the centralizer of `p` under `unitaryCentralizerAdelicConj`, a measure on the
centralizer of `x'`. -/
def unitaryAdelicCentralizerMeasure (x : (Adeles E ⊗[E] A)ˣ) {p : Γ₀} {x' : N₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) :
    Measure (twistedCentralizer (MonoidHom.id N₀) x') :=
  Measure.map (unitaryCentralizerAdelicConj D hG₀ δ x hp hx') μC

instance isMulRightInvariant_unitaryAdelicCentralizerMeasure (x : (Adeles E ⊗[E] A)ˣ)
    {p : Γ₀} {x' : N₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant] :
    (unitaryAdelicCentralizerMeasure D hG₀ δ x hp hx' μC).IsMulRightInvariant :=
  isMulRightInvariant_map (unitaryCentralizerAdelicConj D hG₀ δ x hp hx') μC

instance isFiniteMeasureOnCompacts_unitaryAdelicCentralizerMeasure (x : (Adeles E ⊗[E] A)ˣ)
    {p : Γ₀} {x' : N₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [IsFiniteMeasureOnCompacts μC] :
    IsFiniteMeasureOnCompacts (unitaryAdelicCentralizerMeasure D hG₀ δ x hp hx' μC) :=
  IsFiniteMeasureOnCompacts.map μC (unitaryCentralizerAdelicConj D hG₀ δ x hp hx').toHomeomorph

instance isOpenPosMeasure_unitaryAdelicCentralizerMeasure (x : (Adeles E ⊗[E] A)ˣ)
    {p : Γ₀} {x' : N₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsOpenPosMeasure] :
    (unitaryAdelicCentralizerMeasure D hG₀ δ x hp hx' μC).IsOpenPosMeasure :=
  (unitaryCentralizerAdelicConj D hG₀ δ x hp hx').continuous.isOpenPosMeasure_map
    (unitaryCentralizerAdelicConj D hG₀ δ x hp hx').surjective

/-- The transported measure does not depend on the conjugating unit. -/
theorem unitaryAdelicCentralizerMeasure_eq (x₁ x₂ : (Adeles E ⊗[E] A)ˣ) {p : Γ₀} {x' : N₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hx₁ : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x₁⁻¹ * aE * x₁)
    (hx₂ : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x₂⁻¹ * aE * x₂)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) :
    unitaryAdelicCentralizerMeasure D hG₀ δ x₁ hp hx₁ μC =
      unitaryAdelicCentralizerMeasure D hG₀ δ x₂ hp hx₂ μC := by
  have h : ⇑(unitaryCentralizerAdelicConj D hG₀ δ x₁ hp hx₁) =
      ⇑(unitaryCentralizerAdelicConj D hG₀ δ x₂ hp hx₂) :=
    funext fun t => unitaryCentralizerAdelicConj_apply_eq D hG₀ δ x₁ x₂ hp hx₁ hx₂ t
  rw [unitaryAdelicCentralizerMeasure, unitaryAdelicCentralizerMeasure, h]

/-- At a principal point `p'` with coordinates `y⁻¹ a y`, the transported measure for
`x = 1 ⊗ y` is the image of `μC` under `unitaryCentralizerConj`. -/
theorem unitaryAdelicCentralizerMeasure_rational (y : Aˣ) {p p' : Γ₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hp' : ((rationalNormOneEquiv D p' : D.involution.unitary) : Aˣ) =
      y⁻¹ * D.involution.twistedNorm δ * y)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) :
    unitaryAdelicCentralizerMeasure D hG₀ δ (baseChangeUnit (Adeles E) y) hp
        (unitaryNormOneEquiv_of_rational_conj D hG₀ δ y hp') μC =
      Measure.map (unitaryCentralizerConj D hG₀ δ y hp hp') μC := by
  have h : ⇑(unitaryCentralizerAdelicConj D hG₀ δ (baseChangeUnit (Adeles E) y) hp
      (unitaryNormOneEquiv_of_rational_conj D hG₀ δ y hp')) =
        ⇑(unitaryCentralizerConj D hG₀ δ y hp hp') :=
    funext fun t => (unitaryCentralizerConj_eq_unitaryCentralizerAdelicConj D hG₀ δ y hp hp' t).symm
  rw [unitaryAdelicCentralizerMeasure, h]

/-- Replacing `x` by `x g` for `g ∈ N₀` transports the measure along the conjugation by `g` onto
the centralizer of `g⁻¹ x' g`. -/
theorem unitaryAdelicCentralizerMeasure_mul (x : (Adeles E ⊗[E] A)ˣ) {p : Γ₀} {x' : N₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hx' : ((ι₀ x' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x⁻¹ * aE * x) (g : N₀)
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) :
    unitaryAdelicCentralizerMeasure D hG₀ δ (x * ((ι₀ g : U𝔸) : (Adeles E ⊗[E] A)ˣ)) hp
        (unitaryNormOneEquiv_twistedConj D hG₀ δ x hx' g) μC =
      Measure.map (Langlands.BaseChange.twistedCentralizerConj (MonoidHom.id N₀) x' g)
        (unitaryAdelicCentralizerMeasure D hG₀ δ x hp hx' μC) := by
  rw [unitaryAdelicCentralizerMeasure, unitaryAdelicCentralizerMeasure,
    Measure.map_map
      (map_continuous (Langlands.BaseChange.twistedCentralizerConj (MonoidHom.id N₀) x' g)).measurable
      (map_continuous (unitaryCentralizerAdelicConj D hG₀ δ x hp hx')).measurable]
  congr 1
  funext t
  exact unitaryCentralizerAdelicConj_mul D hG₀ δ x hp hx' g t

/-- **Invariance under conjugation.** Let `x₁'` and `x₂' = g⁻¹ x₁' g` (`g ∈ N₀`) be norm-one
adelic points with coordinates `x₁⁻¹ (1 ⊗ a) x₁` and `x₂⁻¹ (1 ⊗ a) x₂`. Let `μC` on the
centralizer of `p` be right invariant, finite on compacts and positive on open sets, and let `ν₁`,
`ν₂` on the orbit quotients be compatible with Haar measure on `N₀` and the transported measures.
Then the orbit functions of every `φ` are integrable together, and the orbital integrals at `x₁'`
and `x₂'` agree. -/
theorem twistedOrbitalIntegral_unitaryAdelicCentralizerMeasure_eq
    (x₁ x₂ : (Adeles E ⊗[E] A)ˣ) {p : Γ₀} {x₁' x₂' : N₀}
    (hp : ((rationalNormOneEquiv D p : D.involution.unitary) : Aˣ) = D.involution.twistedNorm δ)
    (hx₁ : ((ι₀ x₁' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x₁⁻¹ * aE * x₁)
    (hx₂ : ((ι₀ x₂' : U𝔸) : (Adeles E ⊗[E] A)ˣ) = x₂⁻¹ * aE * x₂) (g : N₀)
    (hg : twistedConj (MonoidHom.id N₀) g x₁' = x₂')
    [m₁ : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x₁'))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x₁'))]
    [m₂ : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x₂'))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x₂'))]
    (μC : Measure (twistedCentralizer (MonoidHom.id N₀) (p : N₀))) [μC.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
    (ν₁ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x₁')))
    (hν₁ : IsCompatible (twistedCentralizer (MonoidHom.id N₀) x₁') (Measure.haar : Measure N₀)
      (unitaryAdelicCentralizerMeasure D hG₀ δ x₁ hp hx₁ μC) ν₁)
    (ν₂ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id N₀) x₂')))
    (hν₂ : IsCompatible (twistedCentralizer (MonoidHom.id N₀) x₂') (Measure.haar : Measure N₀)
      (unitaryAdelicCentralizerMeasure D hG₀ δ x₂ hp hx₂ μC) ν₂) (φ : N₀ → ℂ) :
    (Integrable (twistedOrbitFunction (MonoidHom.id N₀) x₂' φ) ν₂ ↔
        Integrable (twistedOrbitFunction (MonoidHom.id N₀) x₁' φ) ν₁) ∧
      twistedOrbitalIntegral (MonoidHom.id N₀) x₂' ν₂ φ =
        twistedOrbitalIntegral (MonoidHom.id N₀) x₁' ν₁ φ := by
  subst hg
  have e₁ : m₁ = Langlands.BaseChange.leftQuotientMeasurableSpace _ := BorelSpace.measurable_eq
  have e₂ : m₂ = Langlands.BaseChange.leftQuotientMeasurableSpace _ := BorelSpace.measurable_eq
  subst e₁ e₂
  have hμ := unitaryAdelicCentralizerMeasure_eq D hG₀ δ x₂
    (x₁ * ((ι₀ g : U𝔸) : (Adeles E ⊗[E] A)ˣ)) hp hx₂
    (unitaryNormOneEquiv_twistedConj D hG₀ δ x₁ hx₁ g) μC
  rw [unitaryAdelicCentralizerMeasure_mul D hG₀ δ x₁ hp hx₁ g μC] at hμ
  have hν := Langlands.BaseChange.isCompatible_map_twistedConj (MonoidHom.id N₀) x₁' g _ _
    (Measure.haar : Measure N₀) hμ ν₁ hν₁
  have hcl : IsClosed (twistedCentralizer (MonoidHom.id N₀)
      (twistedConj (MonoidHom.id N₀) g x₁') : Set N₀) :=
    Langlands.TraceFormula.isClosed_twistedCentralizer (MonoidHom.id N₀) continuous_id _
  let : MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀)
      (twistedConj (MonoidHom.id N₀) g x₁'))) := Langlands.BaseChange.leftQuotientMeasurableSpace _
  have : BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id N₀)
      (twistedConj (MonoidHom.id N₀) g x₁'))) := Langlands.BaseChange.leftQuotient_borelSpace _
  have heq := IsCompatible.unique hcl hν₂ hν
  subst heq
  exact Langlands.BaseChange.twistedOrbitalIntegral_map_conj (MonoidHom.id N₀) x₁' g ν₁ φ

end Langlands.Shimura.HarrisClozel
