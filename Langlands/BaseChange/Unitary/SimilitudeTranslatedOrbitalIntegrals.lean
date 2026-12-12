import Langlands.BaseChange.Unitary.SimilitudeRegularOrbitPatches
import Langlands.BaseChange.ConcordantScalarTranslate

/-!
# Measures on translated regular similitude orbits

The fixed quotient description gives local constancy for the translated
representatives with the quotient measures transported by equality of
stabilizers.
-/

open Langlands.BaseChange Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.TraceFormula Filter MeasureTheory Set Topology

namespace Langlands.BaseChange.Unitary.SimilitudeModel

noncomputable section

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

/-- The descended orbit test on a common quotient is the pullback of the
orbital test on the quotient by the stabilizer of the parameter. -/
private theorem orbitFunction_comp_quotientEquiv {B G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (θ : G →* G) (r : B → G) {H : Subgroup G}
    (hH : ∀ b, H ≤ twistedCentralizer θ (r b)) (b : B)
    (h : H = twistedCentralizer θ (r b)) (f : G → ℂ) :
    twistedOrbitFunction θ (r b) f ∘ leftQuotientEquivOfEq h =
      fun q => f (twistedOrbitFamily θ r hH (b, q)) := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => rfl

/-- Near the identity point of a family of centralizer translations, the
translated orbital integrals exist and agree with the original integral for
the quotient measures transported by equality of stabilizers. -/
theorem eventually_translatedOrbitalIntegral_eq_of_regularNorm
    {B : Type*} [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B] [TotallyDisconnectedSpace B]
    (θ : C.G →* C.G) (hθ : Continuous θ) (δ : C.G)
    (hClosed : IsClosed (range fun x : C.G => twistedConj θ x δ))
    (N : C.G → C.G) (hN : Continuous N)
    (hNconj : ∀ x z, N (twistedConj θ x z) = x⁻¹ * N z * x)
    (hδ : C.IsRegularSemisimple (N δ)) (s : B → C.G) (hs : Continuous s)
    (hsH : ∀ b, s b ∈ twistedCentralizer θ δ) (b₀ : B) (hs₀ : s b₀ = 1)
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) [IsFiniteMeasureOnCompacts ν]
    (f : SchwartzBruhat C.G) :
    ∀ᶠ b in 𝓝 b₀, ∃ h : twistedCentralizer θ δ = twistedCentralizer θ (s b * δ),
      let ν' := ν.map (leftQuotientEquivOfEq h)
      Integrable (twistedOrbitFunction θ (s b * δ) f) ν' ∧
        twistedOrbitalIntegral θ (s b * δ) ν' f = twistedOrbitalIntegral θ δ ν f := by
  let r (b : B) := s b * δ
  let H := twistedCentralizer θ δ
  let hH : ∀ b, H ≤ twistedCentralizer θ (r b) := fun b =>
    C.twistedCentralizer_le_mul_of_regularNorm θ N hNconj hδ (hsH b)
  have hr₀ : r b₀ = δ := by simp [r, hs₀]
  have h₀ : C.IsRegularSemisimple (N (r b₀)) := hr₀.symm ▸ hδ
  have hbase : (fun q => f (twistedOrbitFamily θ r hH (b₀, q))) = twistedOrbitFunction θ δ f := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change f (twistedConj θ x (r b₀)) = f (twistedConj θ x δ)
      rw [hr₀]
  filter_upwards [C.eventually_integrable_eq_mul_orbit_of_regularNorm θ hθ δ hClosed N hN hNconj
    s hs hδ hsH ν f b₀ h₀] with b hb
  obtain ⟨hbH, hi, he⟩ := hb
  let h : H = twistedCentralizer θ (r b) := hbH.symm
  let e := (leftQuotientEquivOfEq h).toMeasurableEquiv
  have hf : twistedOrbitFunction θ (r b) f ∘ e =
      fun q => f (twistedOrbitFamily θ r hH (b, q)) :=
    orbitFunction_comp_quotientEquiv θ r hH b h f
  refine ⟨h, (integrable_map_equiv e _).mpr ?_, ?_⟩
  · change Integrable (twistedOrbitFunction θ (r b) f ∘ e) ν
    rw [hf]
    exact hi
  · change (∫ q, twistedOrbitFunction θ (r b) f q ∂ν.map e) = twistedOrbitalIntegral θ δ ν f
    rw [integral_map_equiv e]
    change (∫ q, (twistedOrbitFunction θ (r b) f ∘ e) q ∂ν) = twistedOrbitalIntegral θ δ ν f
    rw [hf, he, hbase]
    rfl

end

end Langlands.BaseChange.Unitary.SimilitudeModel
