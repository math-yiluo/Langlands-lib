import Langlands.Covering.GenuineEnvelopingDerivatives
import Langlands.Global.ArchimedeanCovarianceProof

/-! # Right translation and the enveloping action on adelic covers -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.Covering.GenuineAutomorphic

open Filter Langlands.Global _root_.Topology
open ArchimedeanGL (EnvelopingAlgebra SmoothFunctions envelopingAction envelopingConjugation
  smoothLeftTranslation smoothRightAction)

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* AdelicGL K r} {φ : E → ℂ}

private theorem conjugation_tendsto_one (y : E) :
    Tendsto (fun z => y⁻¹ * z * y) (𝓝 (1 : E)) (𝓝 1) := by
  have hc : Continuous (fun z => y⁻¹ * z * y) :=
    (continuous_const.mul continuous_id).mul continuous_const
  simpa only [mul_one, inv_mul_cancel] using hc.tendsto 1

omit [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem projection_conjugate_of_archimedean {y z : E} {x : InfiniteAdelicGL K r}
    (hx : p z = AdelicGL.ofInfinite K r x) :
    let a := AdelicGL.infinite K r (p y)
    p (y⁻¹ * z * y) = AdelicGL.ofInfinite K r (a⁻¹ * x * a) := by
  apply (AdelicGL.split K r).injective
  apply Prod.ext
  · change AdelicGL.infinite K r _ = AdelicGL.infinite K r _
    simp only [map_mul, map_inv, hx, AdelicGL.infinite_ofInfinite]
  · change AdelicGL.finite K r _ = AdelicGL.finite K r _
    simp only [map_mul, map_inv, hx, AdelicGL.finite_ofInfinite, mul_one, inv_mul_cancel, inv_one]

/-- The slice of a right translate is obtained by conjugating its argument
by the archimedean component of the translating element. -/
theorem IsArchimedeanSlice.comp_mul_right {e y : E} {h : SmoothFunctions K r}
    (hh : IsArchimedeanSlice p φ (e * y) h.val) :
    let a := AdelicGL.infinite K r (p y)
    IsArchimedeanSlice p (fun x => φ (x * y)) e
      (smoothLeftTranslation K r a⁻¹ (smoothRightAction K r a h)).val := by
  filter_upwards [conjugation_tendsto_one y hh] with z hz x hx
  simp only [ArchimedeanGL.smoothLeftTranslation_apply, ArchimedeanGL.smoothRightAction_apply]
  simpa only [mul_assoc, mul_inv_cancel_left] using hz _ (projection_conjugate_of_archimedean hx)

/-- Right translation preserves archimedean smoothness. -/
theorem IsArchimedeanSmooth.comp_mul_right (hf : IsArchimedeanSmooth p φ) (y : E) :
    IsArchimedeanSmooth p (fun x => φ (x * y)) := by
  intro e
  obtain ⟨h, hh⟩ := hf (e * y)
  exact ⟨_, hh.comp_mul_right⟩

/-- Right translation preserves finite level by conjugating the neighborhood
of invariance. -/
theorem HasFiniteLevel.comp_mul_right (hf : HasFiniteLevel p φ) (y : E) :
    HasFiniteLevel p (fun x => φ (x * y)) := by
  filter_upwards [conjugation_tendsto_one y hf] with z hz hzinf e
  have hproj : AdelicGL.infinite K r (p (y⁻¹ * z * y)) = 1 := by
    simp only [map_mul, map_inv, hzinf, mul_one, inv_mul_cancel]
  simpa only [mul_assoc, mul_inv_cancel_left] using hz hproj (e * y)

/-- Right translation intertwines the slice derivative with the derivative
conjugated by the archimedean component. -/
theorem envelopingDerivative_comp_mul_right (hp : IsOpenMap p) (hf : IsArchimedeanSmooth p φ)
    (D : EnvelopingAlgebra K r) (y e : E) :
    envelopingDerivative p
        (envelopingConjugation K r (AdelicGL.infinite K r (p y)) D) (fun x => φ (x * y)) e =
      envelopingDerivative p D φ (e * y) := by
  obtain ⟨h, hh⟩ := hf (e * y)
  rw [envelopingDerivative_eq_of_slice hp _ hh.comp_mul_right,
    envelopingDerivative_eq_of_slice hp D hh, ArchimedeanGL.envelopingAction_leftTranslation_apply,
    ← ArchimedeanGL.envelopingRightCovariance K r, ArchimedeanGL.smoothLeftTranslation_apply,
    ArchimedeanGL.smoothRightAction_apply, mul_one, inv_mul_cancel]

/-- Right translation preserves archimedean smoothness and finite level, and
it conjugates their enveloping differentiation by the archimedean component. -/
def AdelicCoverEnvelopingRightTranslationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (r : ℕ) (E : Type v)
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* AdelicGL K r),
    IsOpenMap p → ∀ (φ : E → ℂ), IsArchimedeanSmooth p φ → HasFiniteLevel p φ → ∀ y : E,
      IsArchimedeanSmooth p (fun x => φ (x * y)) ∧ HasFiniteLevel p (fun x => φ (x * y)) ∧
        ∀ (D : EnvelopingAlgebra K r) (e : E),
          envelopingDerivative p (envelopingConjugation K r (AdelicGL.infinite K r (p y)) D)
            (fun x => φ (x * y)) e = envelopingDerivative p D φ (e * y)

theorem adelicCoverEnvelopingRightTranslation : AdelicCoverEnvelopingRightTranslationStatement.{u, v} :=
  fun _ _ _ _ _ _ _ _ _ hp _ hf hlevel y =>
    ⟨hf.comp_mul_right y, hlevel.comp_mul_right y, fun D e =>
      envelopingDerivative_comp_mul_right hp hf D y e⟩

end Langlands.Covering.GenuineAutomorphic
