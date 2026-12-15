import Langlands.Shimura.Unitary.HarrisClozelIntegratedProductTrace
import Langlands.Shimura.Unitary.HarrisClozelComplexOrientation
import Langlands.Shimura.Unitary.HarrisClozelBoundedOccurrence
import Langlands.Shimura.Unitary.HarrisClozelRealAssociatedStableMatching

/-! # Twisted trace detection in complex signature coordinates -/

noncomputable section

open MeasureTheory Langlands.Archimedean Langlands.Analysis.OperatorIdeals
  Langlands.TraceFormula.MultiPlace Langlands.Analysis
open Langlands.Algebra Langlands.RealReductive.ComplexGroupGK Langlands.Shimura.ClozelRealPlace
open scoped Classical CompactlySupported

namespace Langlands.Shimura.HarrisClozel
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] complexGroup_borelSpace
attribute [local instance] complexGroup_secondCountableTopology complexGroup_locallyCompactSpace

variable {n : ℕ} {ι A E : Type} [Fintype ι] [Group A] [TopologicalSpace A]
  [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Product of the complex tests pulled back along the signature coordinates. -/
def complexProductTest (e : A ≃ₜ* (ι → ComplexGroup n))
    (f : ι → C_c(ComplexGroup n, ℂ)) (z : A) : ℂ := ∏ i, f i (e z i)

private theorem localTwistedOccurrence (π : ComplexGroup n →* (E →L[ℂ] E))
    (hn : ∀ g x, ‖π g x‖ = ‖x‖) (μ : Measure (ComplexGroup n)) [μ.IsHaarMeasure]
    (hm : ∀ x, AEStronglyMeasurable (fun g => π g x) μ)
    (f : C_c(ComplexGroup n, ℂ)) (Y : E →L[ℂ] E)
    (p : ℕ) (a : Fin n → ℤ) (ha : StrictAnti a)
    (hf : HasTwistedTracesOfWeight (AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p)
      μ (baseChangeWeight a) f)
    (hy : ∀ g x, Y (π g x) =
      π ((AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p).inverseUnits g) (Y x))
    (P : ComplexGroupRepresentation n)
    (hp : HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight a))
    (ho : ∃ D : boundedIntertwiners P.action π, D.val ≠ 0) :
    Nonempty (TwistedOccurrence π (integrate μ π hn hm f) Y) := by
  obtain ⟨U, hu, t, ht, T, hT, he, hi⟩ := exists_complexTwist_trace p a ha P hp hf
  refine ⟨⟨P.Space, P.action, P.unitary, P.irreducible, ho, _,
    (AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n p).inverseUnits.surjective,
    U, hu, hy, T, hT, he.symm ▸ ht, ?_⟩⟩
  intro D x
  rw [integrate_eq μ π hn hm f (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport),
    integratedIsometricAction_apply, (hi x).2, ← D.val.integral_comp_comm (hi x).1]
  refine integral_congr_ae (.of_forall fun g => ?_)
  change f g • π g (D.val (U x)) = D.val (f g • P.action g (U x))
  rw [map_smul, D.property g (U x)]

/-- Local tests of regular weight detect the infinite representation for product measure
in the given coordinates. -/
theorem complexProductTest_detects (e : A ≃ₜ* (ι → ComplexGroup n))
    (μ : ι → Measure (ComplexGroup n)) [∀ i, (μ i).IsHaarMeasure]
    (ν : Measure A) (he : Measure.map e.symm (Measure.pi μ) = ν)
    (π : A →* (E →L[ℂ] E)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
    (hc : IsContinuousRepresentation π) (hi : IsTopologicallyIrreducible π)
    (Y : E →L[ℂ] E) (hb : Function.Bijective Y)
    (f : ι → C_c(ComplexGroup n, ℂ)) (p : ι → ℕ) (a : ι → Fin n → ℤ)
    (ha : ∀ i, StrictAnti (a i))
    (hf : ∀ i, HasTwistedTracesOfWeight (AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n (p i))
      (μ i) (baseChangeWeight (a i)) (f i))
    (hy : ∀ i g x, Y (π (e.symm (Pi.mulSingle i g)) x) =
      π (e.symm (Pi.mulSingle i
        ((AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n (p i)).inverseUnits g))) (Y x))
    (ho : ∀ i, ∃ P : ComplexGroupRepresentation n,
      HasInfinitesimalCharacterOfWeight P.lie (baseChangeWeight (a i)) ∧
      HasBoundedOccurrence π (e.symm.toMonoidHom.comp
        (MonoidHom.mulSingle (fun _ : ι => ComplexGroup n) i)) P.action) :
    ∃ h : Integrable (complexProductTest e f) ν,
      let T := integratedIsometricAction ν π hn (fun x =>
        (hc.comp (continuous_id.prodMk (continuous_const (y := x)))).aestronglyMeasurable)
          (complexProductTest e f) h
      IsTraceClass T ∧ operatorTrace (T.comp Y) ≠ 0 := by
  have hc' (x : E) : Continuous (fun g => π g x) := hc.comp (continuous_id.prodMk continuous_const)
  let ρ := π.comp e.symm.toMonoidHom
  have hir : IsTopologicallyIrreducible ρ := by
    refine ⟨hi.1, fun Q hq hinv => hi.2 Q hq (fun g => ?_)⟩
    obtain ⟨u, rfl⟩ := e.symm.surjective g
    exact hinv u
  let X := integrate ν π hn (fun x => (hc' x).aestronglyMeasurable) (complexProductTest e f)
  have hx : IsTraceClass X ∧ operatorTrace (X.comp Y) ≠ 0 := by
    unfold X
    have eq : complexProductTest e f ∘ e.symm = fun z => ∏ i, f i (z i) := by
      funext z
      simp only [Function.comp_apply, complexProductTest, e.apply_symm_apply]
    rw [integrate_equiv e.symm (Measure.pi μ) ν he π hn hc', eq]
    refine integrated_product_trace_ne ρ μ (fun g => hn (e.symm g))
      (fun x => (hc' x).comp e.symm.continuous) (fun i => f i) hir Y hb (fun i => ?_)
    obtain ⟨P, hp, hP⟩ := ho i
    exact localTwistedOccurrence (coordinateAction ρ i) _ (μ i) _ (f i) Y (p i) (a i) (ha i)
      (hf i) (hy i) P hp hP
  have h : Integrable (complexProductTest e f) ν := by
    by_contra hnint
    apply hx.2
    unfold X
    rw [integrate_of_not_integrable _ _ _ _ _ hnint, ContinuousLinearMap.zero_comp,
      operatorTrace_zero]
  refine ⟨h, ?_⟩
  unfold X at hx
  rw [integrate_eq _ _ _ _ _ h] at hx
  exact hx

end Langlands.Shimura.HarrisClozel
