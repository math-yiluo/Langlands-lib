import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFinite
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPicture

/-! # Evaluating a varying Jacquet functional on compact-finite operator families -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean MeasureTheory

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual} {U : Subgroup G} {χ : U →* ℂˣ}

/-- Pull the varying form back to the smooth fiber at zero. -/
def fixedForm (τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup) (q : ℂ → Q.ComplexDual)
    (Ω : ∀ z, Whittaker.functionals U χ (Ind Q τ (q z))) (z : ℂ) :
    Module.Dual ℂ (Q.normalizedInductionSmooth τ (q 0)) :=
  (Ω z).val.comp (flatTransport τ (q 0) (q z)).toLinearMap

theorem fixedForm_inPicture (Ω : ∀ z, Whittaker.functionals U χ (Ind Q τ (q z)))
    (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))) (z : ℂ)
    (F : P.normalizedInductionSmooth σ (p 0)) :
    fixedForm τ q Ω z (inPicture (p 0) (q 0) (A z) F) =
      (Ω z).val (A z (flatTransport σ (p 0) (p z) F)) := by
  simp only [fixedForm, LinearMap.comp_apply, LinearEquiv.coe_coe, inPicture_apply,
    flatTransport_trans, flatTransport_self]

variable [MeasurableSpace G] {c : JacquetCell U} {ω : Module.Dual ℂ τ.Space}
    {D B : Set ℂ} {Ω : ∀ z, Whittaker.functionals U χ (Ind Q τ (q z))}

theorem Continues.fixedForm_analytic (h : Continues c χ τ q ω Ω D B)
    (F : Q.normalizedInductionSmooth τ (q 0)) :
    AnalyticOnNhd ℂ (fun z => fixedForm τ q Ω z F) D :=
  h.analytic _ (flatTransport_flat q F)

theorem Continues.pairing (h : Continues c χ τ q ω Ω D B)
    (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z)))
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    {F : P.normalizedInductionSmooth σ (p 0)} (hF : F ∈ kFiniteVectors (Ind P σ (p 0)) R.maximalCompact)
    (C : (ℂ → ℂ) → Prop)
    (hs : ∀ (n : ℕ) (f : Fin n → ℂ → ℂ), (∀ j, C (f j)) → C (∑ j, f j))
    (hm : ∀ f g, C f → C g → C (f * g))
    (hc : ∀ f, AnalyticOnNhd ℂ f D → C f)
    (hA : ∀ L : Q.normalizedInductionSpace τ (q 0) →L[ℂ] ℂ,
      C (fun z => L (Q.normalizedInductionEmbed τ (q 0) (inPicture (p 0) (q 0) (A z) F)))) :
    C (fun z => (Ω z).val (A z (flatTransport σ (p 0) (p z) F))) := by
  have ht := inPicture_pairing (p := p) (q := q) (p 0) (q 0) A ha hF (fixedForm τ q Ω) C
    hs hm hA (fun H _ => hc _ (h.fixedForm_analytic H))
  simpa only [fixedForm_inPicture (p := p) Ω A] using ht

private theorem continuousAt_sum (n : ℕ) (f : Fin n → ℂ → ℂ)
    (hf : ∀ j, ContinuousAt (f j) 0) : ContinuousAt (∑ j, f j) 0 := by
  suffices ∀ s : Finset (Fin n), ContinuousAt (∑ j ∈ s, f j) 0 from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact continuousAt_const (y := (0 : ℂ))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i).add ih

namespace WeylLift

variable {w : WeylLift P Q} {J N : ∀ z, w.Operator σ (p z)}
    {Ωw : ∀ z, Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter (p z)))}

/-- Jacquet analyticity and scalar tests on Hilbert induction suffice.
The Jacquet functional is applied to smooth vectors throughout. -/
theorem FiniteTests.of_hilbert {ωw : Module.Dual ℂ (w.act σ).Space}
    (ha : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)
    (h : Continues c χ (w.act σ) (fun z => w.parameter (p z)) ωw Ωw D B)
    (hJ : ∀ F ∈ kFiniteVectors (Ind P σ (p 0)) R.maximalCompact,
      ∀ L : Q.normalizedInductionSpace (w.act σ) (w.parameter (p 0)) →L[ℂ] ℂ,
      MeromorphicOn (fun z => L (Q.normalizedInductionEmbed (w.act σ) (w.parameter (p 0))
        (inPicture (p 0) (w.parameter (p 0)) (J z) F))) D)
    (hN : ∀ F ∈ kFiniteVectors (Ind P σ (p 0)) R.maximalCompact,
      ∀ L : Q.normalizedInductionSpace (w.act σ) (w.parameter (p 0)) →L[ℂ] ℂ,
      ContinuousAt (fun z => L (Q.normalizedInductionEmbed (w.act σ) (w.parameter (p 0))
        (inPicture (p 0) (w.parameter (p 0)) (N z) F))) 0) :
    w.FiniteTests σ p J N Ωw D where
  mero F hF := h.pairing (p := p) J ha hF (fun f => MeromorphicOn f D)
    (fun _ _ h => MeromorphicOn.sum (fun j _ => h j)) (fun _ _ hf hg => hf.mul hg)
    (fun _ hf => hf.meromorphicOn) (hJ F hF)
  regular F hF := h.pairing (p := p) N ha hF (fun f => ContinuousAt f 0)
    continuousAt_sum (fun _ _ hf hg => hf.mul hg) (fun _ hf => (hf 0 h.zero).continuousAt)
    (hN F hF)

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
