import Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Pullback of a local stable sum along a group comparison -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)

namespace Langlands.BaseChange.Unitary.SimilitudeFibreRepresentatives

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {X Y : Type} [Group X] [Group Y] [TopologicalSpace X] [TopologicalSpace Y]
  {θ : X →* X} {τ : Y →* Y} {P : Set X} {p : Y → Prop}
  (r : SimilitudeFibreRepresentatives τ p) (e : X ≃ₜ* Y)
  (he : ∀ x, e (θ x) = τ (e x)) (hP : ∀ x, p (e x) ↔ x ∈ P)

include he in
private theorem conjugate_map_iff (x y : X) :
    IsTwistedConjugate ⊤ τ (e x) (e y) ↔ IsTwistedConjugate ⊤ θ x y := by
  constructor
  · rintro ⟨g, _, h⟩
    refine ⟨e.symm g, Subgroup.mem_top _, e.injective ?_⟩
    rw [map_mul, map_mul, map_inv, he, ContinuousMulEquiv.apply_symm_apply, h]
  · rintro ⟨g, _, h⟩
    exact ⟨e g, Subgroup.mem_top _, by rw [← he, ← map_inv, ← map_mul, ← map_mul, h]⟩

/-- Use the same indices and transport the representatives by the inverse equivalence. -/
def pullback : ConjugacyRepresentatives θ P where
  count := r.count
  rep := fun i => ⟨e.symm (r.point i), (hP _).mp (by
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact r.mem_fibre i)⟩
  covers := by
    intro x
    obtain ⟨i, hi⟩ := r.covers (e x.val) ((hP _).mpr x.property)
    refine ⟨i, (conjugate_map_iff e he (e.symm (r.point i)) x.val).mp ?_⟩
    rwa [ContinuousMulEquiv.apply_symm_apply]
  distinct := by
    intro i j h
    have h' := (conjugate_map_iff e he (e.symm (r.point i)) (e.symm (r.point j))).mpr h
    rw [ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply] at h'
    exact r.distinct i j h'

variable [IsTopologicalGroup X] [IsTopologicalGroup Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [T2Space Y] [LocallyCompactSpace Y] {μ : Measure X} {ν : Measure Y}
  (o : RegularOrbitalMeasures θ μ P) (m : SimilitudeLocalOrbitalMeasures τ ν)
  (hτ : Continuous τ) (hμ : Measure.map e μ = ν)
  (hc : ∀ x : P, Measure.map (twistedCentralizerEquiv e θ τ he x.val) (o.centralizer x) =
    m.centralizer (e x.val))

include hτ hμ hc in
theorem value_map (x : P) (f : Y → ℂ) :
    m.value f (e x.val) = twistedOrbitalIntegral θ x.val (o.quotient x) (f ∘ e) := by
  let := o.rightInvariant x
  let := m.centralizerRightInvariant (e x.val)
  let := m.centralizerHaar (e x.val)
  have hmap := isCompatible_map_twistedOrbit e θ τ he x.val μ (o.centralizer x) (o.quotient x)
    (o.compatible x)
  have hm : IsCompatible (twistedCentralizer τ (e x.val)) ν (m.centralizer (e x.val))
      (Measure.map (twistedOrbitQuotientEquiv e θ τ he x.val) (o.quotient x)) := by
    convert hmap using 1
    · exact hμ.symm
    · exact (hc x).symm
  have hq := IsCompatible.unique (Langlands.TraceFormula.isClosed_twistedCentralizer τ hτ _)
    (m.compatible (e x.val)) hm
  unfold SimilitudeLocalOrbitalMeasures.value
  rw [hq]
  exact (integrable_and_twistedOrbitalIntegral_map_equiv e θ τ he x.val (o.quotient x) f).2

include hτ hμ hc in
theorem sum_eq_pullback (f : Y → ℂ) :
    (∑ i, m.value f (r.point i)) =
      (r.pullback e he hP).signedOrbitalIntegral o (fun _ => 1) (f ∘ e) := by
  unfold ConjugacyRepresentatives.signedOrbitalIntegral
  apply Finset.sum_congr rfl
  intro i _
  rw [one_mul, ← value_map e he o m hτ hμ hc]
  change m.value f (r.point i) = m.value f (e (e.symm (r.point i)))
  rw [ContinuousMulEquiv.apply_symm_apply]

end Langlands.BaseChange.Unitary.SimilitudeFibreRepresentatives
