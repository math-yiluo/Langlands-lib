import Langlands.Covering.KazhdanPatterson.KPTraceAuxiliaryVanishing
import Langlands.Covering.KazhdanPatterson.KPTraceRegularMeasures
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.RegularCentralizer
import Langlands.TraceFormula.TwistedOrbitalPrescribedFactor

/-! # Vanishing of a factored orbital integral -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {F A : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
local notation "L" => GeneralLinear r F

section Product
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Along the orbit of `δ` the first local factor of the test is `φ`.
The complementary factor can depend on the class. -/
def kpTracePlaceFactor (D : GeneralLinear r F × A ≃ₜ* G) (δ : G) (f : G → ℂ) (φ : L → ℂ) : Prop :=
  ∃ ψ : A → ℂ, ∀ g : G, f (g⁻¹ * δ * g) =
    φ (D.symm (g⁻¹ * δ * g)).1 * ψ (D.symm (g⁻¹ * δ * g)).2

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [IsTopologicalGroup A] [IsTopologicalGroup G] in
theorem kpTracePlaceFactor.of_product (D : GeneralLinear r F × A ≃ₜ* G) (δ : G)
    {f : G → ℂ} {φ : L → ℂ} (ψ : A → ℂ) (h : ∀ a b, f (D (a,b)) = φ a * ψ b) :
    kpTracePlaceFactor D δ f φ := by
  refine ⟨ψ, fun g => ?_⟩
  simpa only [Prod.mk.eta, ContinuousMulEquiv.apply_symm_apply] using
    h (D.symm (g⁻¹ * δ * g)).1 (D.symm (g⁻¹ * δ * g)).2

variable [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]

set_option maxHeartbeats 800000 in
theorem kpTracePlaceFactor.orbital_zero {D : GeneralLinear r F × A ≃ₜ* G} {δ : G}
    {f : G → ℂ} {φ : L → ℂ} (h : kpTracePlaceFactor D δ f φ)
    (hr : IsRegularSemisimple (D.symm δ).1) (hz : kpTraceOrbitalZero (D.symm δ).1 φ)
    (hc : ∀ a b : twistedCentralizer (MonoidHom.id G) δ, a * b = b * a)
    {Γ : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (d : TwistedGeometricMeasures Γ (MonoidHom.id G) δ μ) :
    orbitalIntegral δ d.orbital f = 0 := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := D.toHomeomorph.t2Space
  let : MeasurableSpace L := borel L
  let : BorelSpace L := ⟨rfl⟩
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let C₁ := glCentralizer (D.symm δ).1
  let C₂ := twistedCentralizer (MonoidHom.id A) (D.symm δ).2
  have h₁ : IsClosed (C₁ : Set L) := isClosed_twistedCentralizer (MonoidHom.id L) continuous_id _
  have h₂ : IsClosed (C₂ : Set A) := isClosed_twistedCentralizer (MonoidHom.id A) continuous_id _
  have hC := isClosed_twistedCentralizer (MonoidHom.id G) continuous_id δ
  let : LocallyCompactSpace C₁ := h₁.locallyCompactSpace
  let : BorelSpace C₁ := Subtype.borelSpace (· ∈ C₁)
  let μL : Measure L := Measure.haar
  let : μL.IsMulRightInvariant := generalLinear_haar_rightInvariant F r μL
  let μ₁ : Measure C₁ := Measure.haar
  let : μ₁.IsMulRightInvariant := ⟨fun t => by
    rw [show (· * t) = (t * ·) from funext fun s => glCentralizer_mul_comm hr s t,
      map_mul_left_eq_self]⟩
  let := d.rightInvariant
  let : d.centralizer.IsMulLeftInvariant := ⟨fun t => by
    rw [show (t * ·) = (· * t) from funext fun s => hc t s, map_mul_right_eq_self]⟩
  let := d.finiteOnCompacts
  let := d.openPos
  let : d.centralizer.IsHaarMeasure := ⟨⟩
  obtain ⟨ν₁, hν₁⟩ := compatibleMeasureExists C₁ h₁ μL μ₁
  obtain ⟨_, hprod⟩ := twistedOrbitalIntegral_product_of_prescribedHaar D
    (MonoidHom.id L) (MonoidHom.id A) (MonoidHom.id G) (fun _ => rfl) δ
    h₁ h₂ hC μL μ μ₁ d.centralizer ν₁ d.orbital hν₁ d.orbital_compatible
  obtain ⟨ψ,hψ⟩ := h
  have he := hprod φ ψ
  rw [show twistedOrbitalIntegral (MonoidHom.id L) (D.symm δ).1 ν₁ φ = 0 from
    hz ν₁ hν₁.regular hν₁.right_invariant, zero_mul] at he
  refine Eq.trans ?_ he
  apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h g => exact hψ g

end Product

open private commute_projected from Langlands.Covering.KazhdanPatterson.KPTraceRegularMeasures

variable {K : Type} [Field K] [NumberField K] [Algebra K F] {n : ℕ}
local notation "H" => AdelicGL.determinantNormOne K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "Δ" => adelicDeterminantNormOneRational K r

/-- Local exceptional vanishing removes the corresponding linear orbital
integrals in the norm-one group for every compatible system of measures. -/
theorem kpTraceExceptionalZero.global [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
    [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H]
    {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (D : GeneralLinear r F × A ≃ₜ* H) (hD : ∀ x : RationalGL K r, (D.symm (R x)).1 = baseChange K F r x)
    {φ : L → ℂ} (hz : kpTraceExceptionalZero K n φ) {f : H → ℂ}
    (hf : ∀ x : RationalGL K r, IsRegularElliptic x → ¬ IsRegularElliptic (x ^ n) →
      kpTracePlaceFactor D (R x) f φ)
    (x : RationalGL K r) (hx : IsRegularElliptic x) (hpow : ¬ IsRegularElliptic (x ^ n))
    (b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ) :
    orbitalIntegral (R x) b.orbital f = 0 := by
  refine (hf x hx hpow).orbital_zero ?_ ?_ ?_ b
  · rw [hD]; exact isRegularSemisimple_baseChange hx.1
  · rw [hD]; exact hz x hx.1 hpow
  · exact fun a b => Subtype.ext (commute_projected (MonoidHom.id H) _ x rfl hx.1 a b).eq

end Langlands.KazhdanPatterson
