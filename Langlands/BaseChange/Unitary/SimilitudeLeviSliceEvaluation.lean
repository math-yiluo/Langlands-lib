import Langlands.BaseChange.Unitary.SimilitudeLeviOrbitalEvaluation
import Langlands.BaseChange.Unitary.SimilitudeLeviProductReference
import Langlands.BaseChange.Unitary.SimilitudeLeviSatakeExpansion

/-! # Evaluation of spherical slices with transport in an ambient group -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.BaseChange.Unitary

open MeasureTheory _root_.Topology Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.HarmonicAnalysis Langlands.Shimura
open scoped NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {H J G : Type*} [Group H] [Group J] [Group G]
  [TopologicalSpace H] [TopologicalSpace J] [TopologicalSpace G]
  [IsTopologicalGroup H] [IsTopologicalGroup J] [IsTopologicalGroup G]
  [MeasurableSpace H] [BorelSpace H] [MeasurableSpace J] [BorelSpace J]
  [MeasurableSpace G] [BorelSpace G]
  (D : G ≃ₜ* H × J) (σ : H →* H) (μH : Measure H) (δ : G)

/-- The leading orbit evaluates a given slice and its centralizer measure
has the required normalization relative to the last factor. -/
def OrbitalSliceEvaluation (q : ℝ≥0) (κ : Measure G) (ν : Measure J) (f : G → ℂ) (g : J → ℂ) : Prop :=
  ∃ m : OrbitalMeasuresAt σ μH (D δ).1,
    κ = q • ((m.centralizer.map Subtype.val).prod ν).map D.symm ∧
      orbitalSlice D.symm σ δ m.quotient f = g

variable {A B R : Type*} [Group A] [Group B] [Group R]
  [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace R]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology B]
  [SecondCountableTopology J] (e : A × B ≃ₜ* R) (α : Measure A) (β : Measure B)
  [SigmaFinite β] {M : Type*} [MeasurableSpace M] {ι : G → M}
  {ρ : Measure R} {q : ℝ≥0} {κ : Measure G} {ν : Measure J}

omit [IsTopologicalGroup H] [IsTopologicalGroup J] [IsTopologicalGroup G] in
/-- Recover the measure inside the product group from its image under a
measurable embedding, for instance the inclusion of a closed Levi. -/
theorem eq_prod_of_ambient_reference (hι : MeasurableEmbedding ι)
    (hρ : ρ = q • productReference e α β) {u : A → H} {v : B → J} {t : R → M}
    (hu : Measurable u) (hv : Measurable v) (ht : Measurable t)
    (h : ∀ a b, t (e (a, b)) = ι (D.symm (u a, v b)))
    (ho : κ.map ι = ρ.map t) :
    κ = q • ((α.map u).prod (β.map v)).map D.symm := by
  have he : Measurable (⇑e) := e.continuous.measurable
  have hD : Measurable (⇑D.symm) := D.symm.continuous.measurable
  have heq : t ∘ e = (ι ∘ D.symm) ∘ Prod.map u v := funext fun p => h p.1 p.2
  apply hι.map_injective
  rw [ho, hρ, Measure.map_smul q ht.aemeasurable, productReference, Measure.map_map ht he,
    heq, Measure.map_smul q hι.measurable.aemeasurable, Measure.map_map hι.measurable hD,
    Measure.map_prod_map _ _ hu hv, Measure.map_map (hι.measurable.comp hD) (hu.prodMap hv)]

variable {I : Type*} [Fintype I] [T2Space G] [T2Space J]

omit [MeasurableSpace G] [BorelSpace G] in
theorem levelCombination_apply (K : CompactOpenLevel G) (c : I → ℂ) (g : I → G) (x : G) :
    levelCombination K c g x = ∑ i, c i * levelDoubleCoset K (g i) x := by
  let ev : SchwartzBruhat G →ₗ[ℂ] ℂ :=
    { toFun := fun a => a x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact map_sum ev (fun i => c i • levelDoubleCoset K (g i)) Finset.univ

set_option maxHeartbeats 800000 in
/-- Evaluate a finite sum of spherical products. Only the leading orbital
integrals need to be evaluated on the individual double cosets. -/
theorem orbitalSliceEvaluation_of_reference (hι : MeasurableEmbedding ι)
    (hρ : ρ = q • productReference e α β) {u : A → H} {v : B → J} {t : R → M}
    (hu : Measurable u) (hv : Measurable v) (ht : Measurable t)
    (h : ∀ a b, t (e (a, b)) = ι (D.symm (u a, v b)))
    (ho : κ.map ι = ρ.map t) (hn : ν = β.map v)
    {a : H → H → ℂ} {w : H → ℂ}
    (ha : OrbitalMeasuresAt.Evaluates σ μH (D δ).1 (α.map u) a w)
    (K : CompactOpenLevel G) (L : CompactOpenLevel J)
    (hK : ∀ g x, levelDoubleCoset K g x =
      a (D g).1 (D x).1 * levelDoubleCoset L (D g).2 (D x).2) (c : I → ℂ) (g : I → G) :
    OrbitalSliceEvaluation D σ μH δ q κ ν (levelCombination K c g)
      (levelCombination L (fun i => c i * w (D (g i)).1) (fun i => (D (g i)).2)) := by
  obtain ⟨m, hm, hv'⟩ := ha
  refine ⟨m, ?_, ?_⟩
  · rw [hm, hn]
    exact eq_prod_of_ambient_reference D e α β hι hρ hu hv ht h ho
  · refine (orbitalSlice_sum D.symm σ δ m.quotient c (fun i => a (D (g i)).1)
      (fun i => levelDoubleCoset L (D (g i)).2) _ ?_ (fun i => (hv' _).1)).trans ?_
    · intro x y
      simp only [levelCombination_apply, hK, ContinuousMulEquiv.apply_symm_apply]
    · funext x
      rw [levelCombination_apply]
      exact Finset.sum_congr rfl fun i _ =>
        congrArg (fun z => c i * z * levelDoubleCoset L (D (g i)).2 x) (hv' (D (g i)).1).2

end Langlands.BaseChange.Unitary
