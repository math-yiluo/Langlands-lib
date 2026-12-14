import Langlands.TraceFormula.PiTwistedOrbitalProduct
import Langlands.TraceFormula.TwistedOrbitalPrescribedFactor
import Langlands.BaseChange.OrbitalIntegral

/-! # Factoring quotient integrands over a finite set and a complement -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure QuotientIntegration TraceFormula
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

local notation "C" => twistedCentralizer (MonoidHom.id _)

section Extension
variable {X : Type} [Group X] (δ : X)

private theorem orbit_injective : Function.Injective (twistedOrbitFunction (MonoidHom.id X) δ id) := by
  intro p q
  induction p using Quotient.inductionOn with
  | h x =>
    induction q using Quotient.inductionOn with
    | h y =>
      intro h
      change x⁻¹ * δ * x = y⁻¹ * δ * y at h
      rw [leftQuotient_mk_eq_mk_iff]
      change (y * x⁻¹)⁻¹ * δ * (y * x⁻¹) = δ
      calc
        _ = x * (y⁻¹ * δ * y) * x⁻¹ := by group
        _ = δ := by rw [← h]; group

/-- Extend a function on the centralizer quotient by zero off the orbit. -/
def kpTraceOrbitExtension (f : LeftQuotient (C δ) → ℂ) : X → ℂ :=
  Function.extend (twistedOrbitFunction (MonoidHom.id X) δ id) f 0

theorem kpTraceOrbitExtension_apply (f : LeftQuotient (C δ) → ℂ) (x : X) :
    kpTraceOrbitExtension δ f (x⁻¹ * δ * x) = f (Quotient.mk _ x) :=
  (orbit_injective δ).extend_apply f 0 (Quotient.mk _ x)

theorem kpTraceOrbitExtension_integral [MeasurableSpace (LeftQuotient (C δ))]
    (ν : Measure (LeftQuotient (C δ))) (f : LeftQuotient (C δ) → ℂ) :
    orbitalIntegral δ ν (kpTraceOrbitExtension δ f) = ∫ q, f q ∂ν := by
  apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h x => exact kpTraceOrbitExtension_apply δ f x

end Extension

variable {m : ℕ} {H : Fin m → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
    [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    {J G : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J] [T2Space J]
    [LocallyCompactSpace J] [SecondCountableTopology J] [MeasurableSpace J] [BorelSpace J]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (D : (∀ i, H i) × J ≃ₜ* G) (δ : G)

local notation "x" => Prod.fst (D.symm δ)
local notation "y" => Prod.snd (D.symm δ)

set_option maxHeartbeats 800000 in
/-- A common complementary factor for all products of local quotient integrands. -/
theorem kpTraceOrbitProduct (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (M : Measure (C δ)) [M.IsHaarMeasure] [M.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (C δ))) (hc : IsCompatible (C δ) μ M ν)
    (μi : ∀ i, Measure (H i)) [∀ i, (μi i).IsHaarMeasure]
    (Mi : ∀ i, Measure (C (x i))) [∀ i, (Mi i).IsHaarMeasure] [∀ i, (Mi i).IsMulRightInvariant]
    (νi : ∀ i, Measure (LeftQuotient (C (x i)))) (hi : ∀ i, IsCompatible (C (x i)) (μi i) (Mi i) (νi i))
    (hcomm : ∀ i, ∀ a b : C (x i), a * b = b * a) :
    ∃ νJ : Measure (LeftQuotient (C y)), ∀ (f : ∀ i, LeftQuotient (C (x i)) → ℂ)
      (φ : LeftQuotient (C y) → ℂ) (F : LeftQuotient (C δ) → ℂ),
      (∀ g, F (Quotient.mk _ g) = (∏ i, f i (Quotient.mk _ ((D.symm g).1 i))) *
        φ (Quotient.mk _ (D.symm g).2)) →
      (∫ q, F q ∂ν) = (∏ i, ∫ q, f i q ∂νi i) * ∫ q, φ q ∂νJ := by
  obtain ⟨M₁, ν₁, hfin, hpos, hr, hc₁, hprod, _⟩ := piOrbitalProductConclusion_holds m
    (fun i => MonoidHom.id (H i)) (fun _ => continuous_id) x μi Mi νi hi
  have h₁ := isClosed_twistedCentralizer (MonoidHom.id _) continuous_id x
  have h₂ := isClosed_twistedCentralizer (MonoidHom.id _) continuous_id y
  have hG := isClosed_twistedCentralizer (MonoidHom.id _) continuous_id δ
  have hl : M₁.IsMulLeftInvariant := by
    constructor
    intro a
    rw [show (a * ·) = (· * a) from funext fun b => by
      apply Subtype.ext
      funext i
      let a' := piCentralizerEval _ _ a i
      let b' := piCentralizerEval _ _ b i
      exact congrArg Subtype.val (hcomm i a' b'), map_mul_right_eq_self]
  have : M₁.IsHaarMeasure := ⟨⟩
  let : @BorelSpace (LeftQuotient (twistedCentralizer (piTwist (fun i => MonoidHom.id (H i))) x))
      _ (TraceFormula.leftQuotientBorel _) := ⟨rfl⟩
  obtain ⟨νJ, hsplit⟩ := twistedOrbitalIntegral_product_of_prescribedHaar D
    (piTwist (fun i => MonoidHom.id (H i))) (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) δ
    h₁ h₂ hG (Measure.pi μi) μ M₁ M ν₁ ν hc₁ hc
  refine ⟨νJ, fun f φ F hF => ?_⟩
  let fs := fun i => kpTraceOrbitExtension (x i) (f i)
  have h := hsplit (fun z => ∏ i, fs i (z i)) (kpTraceOrbitExtension y φ)
  rw [hprod fs] at h
  change _ = (∏ i, orbitalIntegral (x i) (νi i) (fs i)) *
    orbitalIntegral y νJ (kpTraceOrbitExtension y φ) at h
  simp only [fs, kpTraceOrbitExtension_integral] at h
  refine Eq.trans ?_ h
  apply integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  induction q using Quotient.inductionOn with
  | h g =>
    rw [hF, twistedOrbitFunction_mk]
    simp only [MonoidHom.id_apply, map_mul, map_inv, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv,
      Prod.snd_inv, Pi.mul_apply, Pi.inv_apply, kpTraceOrbitExtension_apply]

end Langlands.KazhdanPatterson
