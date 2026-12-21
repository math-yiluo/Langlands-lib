import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntire
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSpecialization

/-! # Specialization along lines outside a Jacquet convergence chamber -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean _root_.Topology
open private continuousAt_sum from Langlands.Endoscopy.GenericIntertwining.ArchimedeanPairing

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q S : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual} {U : Subgroup G} {χ : U →* ℂˣ}
  {D : Set ℂ} {Ω : ∀ z, Whittaker.functionals U χ (Ind P σ (p z))}
  {Λ : ∀ z, Whittaker.functionals U χ (Ind Q τ (q z))}

/-- Analyticity in the line parameter, and continuity in the smooth vector
at the specialization point. -/
structure LineForms (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (p : ℂ → P.ComplexDual) (Ω : ∀ z, Whittaker.functionals U χ (Ind P σ (p z))) : Prop where
  analytic : ∀ f : ∀ z, P.normalizedInductionSmooth σ (p z), Flat σ p f →
    AnalyticOnNhd ℂ (fun z => (Ω z).val (f z)) Set.univ
  continuous : Continuous[P.smoothInductionTopology σ (p 0), inferInstance] (Ω 0).val

section
variable [MeasurableSpace G] {c : JacquetCell U} {ω : Module.Dual ℂ σ.Space}
  {Φ : ∀ x, Whittaker.functionals U χ (Ind P σ x)}

theorem EntireJacquet.line (h : EntireJacquet c χ σ ω Φ) (hp : ParameterLine p)
    (hσ : σ.IsUnitary) (hi : Continuous[P.smoothInductionTopology σ (p 0), inferInstance]
      (fun F : P.normalizedInductionSmooth σ (p 0) => ω (F.val 1))) :
    LineForms σ p (fun z => Φ (p z)) :=
  ⟨h.analytic p hp, h.continuous_of_one hσ (p 0) hi⟩

theorem EntireJacquet.finite_line [FiniteDimensional ℂ σ.Space]
    (h : EntireJacquet c χ σ ω Φ) (hp : ParameterLine p) (hσ : σ.IsUnitary) :
    LineForms σ p (fun z => Φ (p z)) :=
  ⟨h.analytic p hp, h.continuous_of_finiteDimensional hσ (p 0)⟩

end

theorem LineForms.left {ε : WeylLift P S} {hε : ε.Carries}
    {Ωε : ∀ z, Whittaker.functionals U χ (Ind S (ε.act σ) (ε.parameter (p z)))}
    (h : LineForms (ε.act σ) (fun z => ε.parameter (p z)) Ωε)
    (hσ : σ.IsUnitary) (hk : ε.rep ∈ R.maximalCompact) :
    LineForms σ p (fun z => Whittaker.functionalsComap (ε.left σ (p z) hε) (Ωε z)) := by
  refine ⟨fun f hf => h.analytic _ (hf.left ε hε hk), ?_⟩
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (p 0)) := P.smoothInductionTopology σ (p 0)
  let : TopologicalSpace ↥(S.normalizedInductionSmooth (ε.act σ) (ε.parameter (p 0))) :=
    S.smoothInductionTopology (ε.act σ) (ε.parameter (p 0))
  exact h.continuous.comp (ε.continuous_left hσ hε hk)

theorem LineForms.pairing (h : LineForms τ q Λ)
    (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z)))
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    {F : P.normalizedInductionSmooth σ (p 0)} (hF : F ∈ kFiniteVectors (Ind P σ (p 0)) R.maximalCompact)
    (C : (ℂ → ℂ) → Prop)
    (hs : ∀ (n : ℕ) (f : Fin n → ℂ → ℂ), (∀ j, C (f j)) → C (∑ j, f j))
    (hm : ∀ f g, C f → C g → C (f * g))
    (hc : ∀ f, AnalyticOnNhd ℂ f Set.univ → C f)
    (hA : ∀ L : Q.normalizedInductionSpace τ (q 0) →L[ℂ] ℂ,
      C (fun z => L (Q.normalizedInductionEmbed τ (q 0) (inPicture (p 0) (q 0) (A z) F)))) :
    C (fun z => (Λ z).val (A z (flatTransport σ (p 0) (p z) F))) := by
  have ht := inPicture_pairing (p := p) (q := q) (p 0) (q 0) A ha hF (fixedForm τ q Λ) C
    hs hm hA (fun H _ => hc _ (h.analytic _ (flatTransport_flat q H)))
  simpa only [fixedForm_inPicture (p := p) Λ A] using ht

namespace WeylLift

variable {w : WeylLift P Q} {J N : ∀ z, w.Operator σ (p z)}
    {Ωw : ∀ z, Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter (p z)))}
    {C r : ℂ → ℂ} {s : ℂ}

theorem HilbertTests.finite (ht : w.HilbertTests σ p J N D)
    (ha : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)
    (hw : LineForms (w.act σ) (fun z => w.parameter (p z)) Ωw) :
    w.FiniteTests σ p J N Ωw D where
  mero F hF := hw.pairing (p := p) J ha hF (fun f => MeromorphicOn f D)
    (fun _ _ h => MeromorphicOn.sum (fun j _ => h j)) (fun _ _ hf hg => hf.mul hg)
    (fun _ hf => (hf.mono (Set.subset_univ D)).meromorphicOn) (ht.mero F hF)
  regular F hF := hw.pairing (p := p) N ha hF (fun f => ContinuousAt f 0)
    continuousAt_sum (fun _ _ hf hg => hf.mul hg)
    (fun _ hf => (hf 0 (Set.mem_univ _)).continuousAt) (ht.regular F hF)

/-- Neither Jacquet integral has to converge on the line of the Weyl comparison. -/
theorem Chamber.line_whittaker (h : w.Chamber σ p J N Ω Ωw C r s D)
    (ht : w.HilbertTests σ p J N D) (hc : IsPreconnected D) (hz : 0 ∈ D) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)
    (ho : LineForms σ p Ω) (hw : LineForms (w.act σ) (fun z => w.parameter (p z)) Ωw) :
    w.WhittakerEquation σ (p 0) (N 0) (Ω 0) (Ωw 0) := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (p 0)) := P.smoothInductionTopology σ (p 0)
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth (w.act σ) (w.parameter (p 0))) :=
    Q.smoothInductionTopology (w.act σ) (w.parameter (p 0))
  have hN := smooth_of_embed hσ (w.act_unitary hσ) (N 0).toLinearMap ht.value
  apply DFunLike.coe_injective
  apply (smoothPresentation σ (p 0) hσ).ext_of_kFinite (hw.continuous.comp hN) ho.continuous
  intro F hF
  exact h.eval (ht.finite ha hw) hc hz hF
    ((ho.analytic _ (flatTransport_flat p F)).mono (Set.subset_univ D))

theorem Chamber.line_exceptional {ε : WeylLift P S} {hε : ε.Carries}
    {Ωε : ∀ z, Whittaker.functionals U χ (Ind S (ε.act σ) (ε.parameter (p z)))}
    (h : w.Chamber σ p J N
      (fun z => Whittaker.functionalsComap (ε.left σ (p z) hε) (Ωε z)) Ωw C r s D)
    (ht : w.HilbertTests σ p J N D) (hc : IsPreconnected D) (hz : 0 ∈ D) (hσ : σ.IsUnitary)
    (ha : Langlands.Archimedean.IsAdmissible (w.act σ).action Q.zeroLevi.maximalCompact)
    (hk : ε.rep ∈ R.maximalCompact)
    (ho : LineForms (ε.act σ) (fun z => ε.parameter (p z)) Ωε)
    (hw : LineForms (w.act σ) (fun z => w.parameter (p z)) Ωw) :
    w.ExceptionalEquation σ (p 0) ε hε (N 0) (Ωε 0) (Ωw 0) :=
  h.line_whittaker ht hc hz hσ ha (ho.left hσ hk) hw

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
