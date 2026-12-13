import Langlands.BaseChange.Unitary.SimilitudeLeviSliceEvaluation
import Langlands.BaseChange.Unitary.SimilitudeLeviOrbitalFibre

/-! # Evaluation of a projected orbital sum -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.BaseChange.Unitary

open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)
open scoped NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {J : Type*} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [MeasurableSpace J] [BorelSpace J] (τ : J →* J) (μJ : Measure J) (Y : Set J)
  (N : J → Measure J → Prop) (g : J → ℂ)

/-- A representative family giving `z` for every compatible family of orbital
measures with the specified normalization on the ambient centralizer images. -/
def HasOrbitalSum (z : ℂ) : Prop :=
  ∃ r : ConjugacyRepresentatives τ Y, ∀ n : RegularOrbitalMeasures τ μJ Y,
    (∀ y : Y, N y.val ((n.centralizer y).map Subtype.val)) →
      r.signedOrbitalIntegral n (fun _ => 1) g = z

/-- The zero test gives zero with every choice of representatives. -/
theorem hasOrbitalSum_zero (hr : Nonempty (ConjugacyRepresentatives τ Y)) (hg : ∀ t, g t = 0) :
    HasOrbitalSum τ μJ Y N g 0 := by
  obtain ⟨r⟩ := hr
  refine ⟨r, fun n _ => Finset.sum_eq_zero fun i _ => ?_⟩
  have he : twistedOrbitFunction τ (r.rep i).val g = fun _ => 0 := by
    funext a
    induction a using Quotient.inductionOn with
    | h a => exact hg _
  simp only [twistedOrbitalIntegral, he, integral_zero, mul_zero]

variable {H G : Type*} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]
  [IsTopologicalGroup H] [IsTopologicalGroup G] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace G] [BorelSpace G] {θ : G →* G} {μ : Measure G} {X : Set G}
  (q : ℝ≥0) (r : ConjugacyRepresentatives θ X) (o : RegularOrbitalMeasures θ μ X) (f : G → ℂ)

/-- For an empty original fibre a zero test on the last group has the
required projected sum, even if the last fibre is nonempty. -/
theorem hasOrbitalSum_of_empty (hr : Nonempty (ConjugacyRepresentatives τ Y))
    (hx : ¬ X.Nonempty) (hg : ∀ t, g t = 0) :
    HasOrbitalSum τ μJ Y N g ((q : ℝ) • r.signedOrbitalIntegral o (fun _ => 1) f) := by
  have he : r.signedOrbitalIntegral o (fun _ => 1) f = 0 :=
    Finset.sum_eq_zero fun i _ => (hx ⟨_, (r.rep i).property⟩).elim
  rw [he, smul_zero]
  exact hasOrbitalSum_zero τ μJ Y N g hr hg

variable [LocallyCompactSpace H] [LocallyCompactSpace J] [LocallyCompactSpace G]
  [SecondCountableTopology H] [SecondCountableTopology J]
  [T2Space H] [T2Space J] [T2Space G] (D : G ≃ₜ* H × J) (σ : H →* H) (μH : Measure H)
  [μH.IsHaarMeasure] [μJ.IsHaarMeasure]

set_option maxHeartbeats 900000 in
/-- A product fibre with evaluated leading slices projects to an orbital sum
on the last factor. The same scalar multiplies every original integral. -/
theorem hasOrbitalSum_of_product (p : OrbitalProductFibre D.symm σ τ θ X Y)
    (hc : Continuous θ) (hμ : μ = (μH.prod μJ).map D.symm)
    (hf : ∀ i, Integrable (twistedOrbitFunction θ (r.rep i).val f) (o.quotient (r.rep i)))
    (hs : ∀ i ν, N (D (r.rep i).val).2 ν → OrbitalSliceEvaluation D σ μH (r.rep i).val q
      ((o.centralizer (r.rep i)).map Subtype.val) ν f g) :
    HasOrbitalSum τ μJ Y N g ((q : ℝ) • r.signedOrbitalIntegral o (fun _ => 1) f) := by
  have hp := D.continuous.comp (hc.comp D.symm.continuous)
  have hσ : Continuous σ := by
    refine (hp.comp (continuous_id.prodMk (continuous_const (y := (1 : J))))).fst.congr ?_
    intro x
    change (D (θ (D.symm (x, 1)))).1 = _
    rw [p.equivariant, D.apply_symm_apply]
  have hτ : Continuous τ := by
    refine (hp.comp ((continuous_const (y := (1 : H))).prodMk continuous_id)).snd.congr ?_
    intro x
    change (D (θ (D.symm (1, x)))).2 = _
    rw [p.equivariant, D.apply_symm_apply]
  refine ⟨p.project r, fun n hn => ?_⟩
  exact (p.smul_sum_eq_project hσ hτ hc hμ q r o n f g hf
    (fun i => hs i _ (hn (p.last (r.rep i))))).symm

end Langlands.BaseChange.Unitary
