import Langlands.BaseChange.Unitary.SimilitudeProjectedAction
import Langlands.TraceFormula.MultiPlace.ProductIntegration

/-! # Separating one local factor in a family of projected traces -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.BaseChange.Unitary

open MeasureTheory HarmonicAnalysis TraceFormula.MultiPlace
open scoped CompactlySupported

variable {G D B H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [LocallyCompactSpace D]
  [SecondCountableTopology D] [MeasurableSpace D] [BorelSpace D]
  [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (d : G × D ≃ₜ* B) (θ : G ≃* G) (σ : H →L[ℂ] H)

/-- A unitary action on a direct product with a twist on the first factor. -/
structure ProductTraceAction where
  π : B →* H →L[ℂ] H
  isometry : ∀ b x, ‖π b x‖ = ‖x‖
  continuous : ∀ x, Continuous (fun b => π b x)
  twist : ∀ g x, σ (π (d (g, 1)) x) = π (d (θ g, 1)) (σ x)
  inverseContinuous : Continuous θ.symm

namespace ProductTraceAction

variable {d θ σ} (A : ProductTraceAction d θ σ) (μ : Measure G) [μ.IsHaarMeasure]
  (ν : Measure B) [ν.IsHaarMeasure]

/-- Normalizing the second Haar measure absorbs the full product measure scalar.
A common tensor factor on the second group gives a common outside operator. -/
theorem projected (w : D → ℂ) (F : SchwartzBruhat G → C_c(B, ℂ))
    (hF : ∀ f p, F f (d p) = f p.1 * w p.2)
    (R : SchwartzBruhat G → H →L[ℂ] H)
    (hR : ∀ f x, R f x = ∫ b, F f b • A.π b (σ x) ∂ν)
    (hfin : ∀ f, FiniteDimensional ℂ (R f).toLinearMap.range) :
    Nonempty (ProjectedAction μ θ R) := by
  obtain ⟨η, hη, hm⟩ := exists_productHaar d μ ν
  let P := A.π.comp d.toMonoidHom
  let L := P.comp (MonoidHom.inl G D)
  let U := P.comp (MonoidHom.inr G D)
  have hP (x : H) : Continuous (fun p => P p x) := (A.continuous x).comp d.continuous
  have hL (x : H) : Continuous (fun g => L g x) :=
    (hP x).comp (continuous_id.prodMk continuous_const)
  have hU (x : H) : Continuous (fun z => U z x) :=
    (hP x).comp (continuous_const.prodMk continuous_id)
  let Y := integrate η U (fun z => A.isometry (d (1, z))) (fun x => (hU x).aestronglyMeasurable) w
  have hcomm (g : G) : Commute (L g) Y := by
    apply commute_integrate
    intro z
    have he : Commute (g, (1 : D)) ((1 : G), z) := by
      change (g, (1 : D)) * ((1 : G), z) = ((1 : G), z) * (g, (1 : D))
      simp
    exact he.map P
  refine ⟨⟨L, fun g => A.isometry (d (g, 1)), hL, Y.comp σ, ?_, A.inverseContinuous, ?_, hfin⟩⟩
  · intro g x
    change Y (σ (A.π (d (g, 1)) x)) = L (θ g) (Y (σ x))
    rw [A.twist]
    exact congrArg (fun T : H →L[ℂ] H => T (σ x)) (hcomm (θ g)).eq.symm
  · intro f x
    have he := integrate_equiv d (μ.prod η) ν hm A.π A.isometry A.continuous (F f)
    have he' : (F f : B → ℂ) ∘ d = fun p => f p.1 * w p.2 := funext (hF f)
    rw [he'] at he
    have hp := integrate_prod μ η P (fun p => A.isometry (d p)) hP f w
    have heq := he.trans hp
    erw [integrate_eq ν _ _ _ (F f) ((F f).continuous.integrable_of_hasCompactSupport (F f).hasCompactSupport),
      integrate_eq μ _ _ _ f (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)] at heq
    rw [hR]
    exact congrArg (fun T : H →L[ℂ] H => T (σ x)) heq

end ProductTraceAction
end Langlands.BaseChange.Unitary
