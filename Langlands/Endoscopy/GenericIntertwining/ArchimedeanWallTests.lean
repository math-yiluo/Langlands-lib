import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFamily
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSpecialization

/-! # Hilbert tests on a transverse line from wall regularization -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.Continuation

open Langlands.RealReductive _root_.MeasureTheory Filter Set ArchimedeanFactors
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} [MeasurableSpace w.domain]
  {μ : Measure w.domain} (a : w.Continuation σ μ) {H : P.splitPart}
  {ν : ℂ → P.ComplexDual} (hσ : σ.IsUnitary) (hw : w.HeightAlong H)
  {U : ∀ t, w.Operator σ t} {c : ℂ → ℂ}

/-- Saturation gives meromorphic tests on every section of the wall coordinate.
Only the auxiliary transversal needs to avoid the denominator divisors. -/
theorem tested_section (hν : ∀ z, ν z H = z) (x : P.ComplexDual) (y : Q.ComplexDual) :
    Tested x y (fun z => a.saturatedValue hσ hw (ν z)) (fun f => MeromorphicOn f univ) := by
  have hH : H ≠ 0 := fun hz => by simpa [hz] using hν 1
  obtain ⟨t, -, ht, hp, -⟩ := P.exists_admissible_wallLine a.toMeromorphicExhaustion hH
    isOpen_univ univ_nonempty
  intro F hF L z hz
  apply (a.tested_curve hp x y F hF L z hz).congr
  filter_upwards [hp.eventually_mem z] with r hr
  have he : P.wallLine H t r H = ν r H := (ht r).trans (hν r).symm
  simp only [pictureCoefficient, a.inPicture_saturatedValue hσ hw hr he]

/-- Recovery of the defining scalar multiple on a punctured line, including
nearby imaginary parameters. -/
theorem section_eq_scaled (hν : ∀ z, ν z H = z) (hc : MeromorphicAt c 0)
    (hu : Wall.Regularizes (P.wallEval H) (fun t => c (t H) • a.saturatedValue hσ hw t) U) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), U (ν z) = c z • a.saturatedValue hσ hw (ν z) := by
  have hH : H ≠ 0 := fun hz => by simpa [hz] using hν 1
  obtain ⟨t, -, ht, hp, -⟩ := P.exists_admissible_wallLine a.toMeromorphicExhaustion hH
    isOpen_univ univ_nonempty
  filter_upwards [hp.eventually_mem 0, hc.eventually_analyticAt] with z hz hcz
  have h : ν z ∈ a.wallDomain H := ⟨P.wallLine H t z, hz, (ht z).trans (hν z).symm⟩
  rw [a.normalized_eq_scaled hH hσ hw hu (by rwa [hν]) h, hν]

/-- Multiplying the regularized operators by a factor continuous at zero
preserves the required normalized tests at that point. -/
theorem hilbertTests_section (hν : ∀ z, ν z H = z) (hp : ContinuousAt ν 0)
    (hu : Wall.Regularizes (P.wallEval H) (fun t => c (t H) • a.saturatedValue hσ hw t) U)
    {d : ℂ → ℂ} (hd : ContinuousAt d 0) :
    w.HilbertTests σ ν (fun z => a.saturatedValue hσ hw (ν z)) (fun z => d z • U (ν z)) univ := by
  have h := hu.2 (ν 0) (by change (ν 0 H).re = 0; rw [hν]; rfl)
  refine ⟨a.tested_section hσ hw hν _ _, ?_, ?_⟩
  · have ht : Tested (ν 0) (w.parameter (ν 0)) (fun z => U (ν z))
        (fun f => ContinuousAt f 0) := by
      intro F _ L
      exact (h.2.2 _ _ F L).continuousAt.comp hp
    exact ht.smul (a := d) (fun f hf => hd.mul hf)
  · let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (ν 0)) :=
      P.smoothInductionTopology σ (ν 0)
    have he := continuous_embed_of_isometry (U (ν 0)).toLinearMap h.2.1
    simp only [Representation.IntertwiningMap.smul_apply, map_smul]
    exact he.const_smul (d 0)

/-- The wall factor omits the half-point epsilon factor of the pinned normalization. -/
theorem epsilon_mul_arthur (A : GradedFactor) (z : ℂ) :
    (A.eps.val (1 / 2 + z) : ℂ) * arthur A z = (A.inverseArthur z)⁻¹ := by
  rw [arthur, ← mul_assoc, mul_div_cancel₀ _ (Units.ne_zero _), GradedFactor.inverseArthur,
    inv_div, ← mul_div_assoc]

/-- Restore the epsilon factor at the shifted wall coordinate. -/
def pinnedValue (A : GradedFactor) (z : ℂ) {x : P.ComplexDual} (T : w.Operator σ x) :
    w.Operator σ x :=
  (A.eps.val (1 / 2 + z) : ℂ) • T

/-- The pinned normalization of one grade on a transverse section. -/
theorem pinned_section (hν : ∀ z, ν z H = z) (hp : ContinuousAt ν 0) (A : GradedFactor)
    (hu : Wall.Regularizes (P.wallEval H)
      (fun t => arthur A (t H) • a.saturatedValue hσ hw t) U) :
    let J := fun z => a.saturatedValue hσ hw (ν z)
    let N := fun z => pinnedValue A z (U (ν z))
    w.HilbertTests σ ν J N univ ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f, N z f = (A.inverseArthur z)⁻¹ • J z f := by
  unfold pinnedValue
  refine ⟨a.hilbertTests_section hσ hw hν hp hu
    (A.eps.entire.continuous.comp (continuous_const.add continuous_id)).continuousAt, ?_⟩
  filter_upwards [a.section_eq_scaled hσ hw hν (arthur_meromorphic A 0) hu] with z hz f
  simp only [Representation.IntertwiningMap.smul_apply, hz, smul_smul, epsilon_mul_arthur]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.Continuation
