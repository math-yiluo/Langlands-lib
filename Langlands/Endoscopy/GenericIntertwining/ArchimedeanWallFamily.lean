import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSaturation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallGluing

/-! # Meromorphy and smooth tests of a regularized wall family -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Manifold _root_.Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.Continuation

open Langlands.RealReductive Langlands.Analysis.Meromorphic

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {w : WeylLift P Q}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  [MeasurableSpace w.domain] {μ : Measure w.domain} (a : w.Continuation σ μ)
  {H : P.splitPart} {c : ℂ → ℂ} {ν : P.ComplexDual}

/-- The ordinary product domain together with all imaginary wall fibers. -/
def normalizedDomain (H : P.splitPart) (c : ℂ → ℂ) : Set P.ComplexDual :=
  ({t : P.ComplexDual | AnalyticAt ℂ c (t H)} ∩ a.wallDomain H) ∪
    {t : P.ComplexDual | (t H).re = 0}

variable (hH : H ≠ 0) (hc : ∀ z, MeromorphicAt c z)

include hH hc in
theorem isOpen_normalizedDomain : IsOpen (a.normalizedDomain H c) := by
  obtain ⟨t, -, ht, hp, -⟩ := P.exists_admissible_wallLine a.toMeromorphicExhaustion hH
    isOpen_univ univ_nonempty
  apply isOpen_iff_mem_nhds.mpr
  rintro ν (hν | hν)
  · exact mem_of_superset (((P.wallEval_meromorphic hc hH).1.inter
      (a.isOpen_wallDomain H)).mem_nhds hν) subset_union_left
  · have he := eventually_nhdsWithin_iff.mp
      (((hc (ν H)).eventually_analyticAt).and (hp.eventually_mem (ν H)))
    have hl : Tendsto (P.wallEval H) (𝓝 ν) (𝓝 (ν H)) := (P.wallEval H).continuous.tendsto ν
    filter_upwards [hl.eventually he] with r hr
    by_cases h : P.wallEval H r = ν H
    · exact Or.inr (show (P.wallEval H r).re = 0 by rw [h]; exact hν)
    · exact Or.inl ⟨(hr h).1, P.wallLine H t (r H), (hr h).2, ht _⟩

variable (hσ : σ.IsUnitary) (hw : w.HeightAlong H) {U : ∀ t, w.Operator σ t}
  (hu : Wall.Regularizes (P.wallEval H) (fun t => c (t H) • a.saturatedValue hσ hw t) U)

include hu in
theorem continuous_normalized (t : P.ComplexDual) : w.SmoothContinuous (U t) := by
  by_cases ht : (t H).re = 0
  · exact (hu.2 t ht).1
  rw [hu.1 t ht]
  exact (a.continuous_saturatedValue hσ hw t).smul _

include hu hH in
theorem normalized_eq_scaled (hν : AnalyticAt ℂ c (ν H)) (h : ν ∈ a.wallDomain H) :
    U ν = c (ν H) • a.saturatedValue hσ hw ν := by
  refine hu.eq_scaled (P.wallDirection H) (P.wallEval_direction hH) hν.continuousAt ?_
  intro F L
  have hm := a.meromorphic_saturatedValue hσ hw F (w.parameter ν) L
  exact (isHolomorphicOn_iff_differentiableOn_scalar.mp hm.2.2.1).continuousOn.continuousAt
    (hm.1.mem_nhds h)

include hu hH hc in
theorem meromorphic_normalized {x : P.ComplexDual} (F : P.normalizedInductionSmooth σ x)
    (y : Q.ComplexDual) (L : Q.normalizedInductionSpace (w.act σ) y →L[ℂ] ℂ) :
    IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) (pictureCoefficient x y U F L)
      (a.normalizedDomain H c) := by
  have hm := (P.wallEval_meromorphic hc hH).mul (a.meromorphic_saturatedValue hσ hw F y L)
  have he : EqOn (pictureCoefficient x y U F L)
      ((fun t : P.ComplexDual => c (t H)) * pictureCoefficient x y
        (a.saturatedValue hσ hw) F L)
      ({t : P.ComplexDual | AnalyticAt ℂ c (t H)} ∩ a.wallDomain H) := by
    intro t ht
    simp only [pictureCoefficient, a.normalized_eq_scaled hH hσ hw hu ht.1 ht.2,
      inPicture_smul, map_smul, smul_eq_mul, Pi.mul_apply]
  refine hm.enlarge_scalar subset_union_left (a.isOpen_normalizedDomain hH hc) ?_ he
  rintro t (ht | ht)
  · have hd := (isHolomorphicOn_iff_differentiableOn_scalar.mp hm.2.2.1).differentiableAt
      (hm.1.mem_nhds ht)
    exact (hd.congr_of_eventuallyEq (he.eventuallyEq_of_mem (hm.1.mem_nhds ht))).differentiableWithinAt
  · exact ((hu.2 t ht).2.2 x y F L).differentiableAt.differentiableWithinAt

include hu hH hc in
theorem meromorphic_smooth_normalized {x : P.ComplexDual} {y : Q.ComplexDual}
    (F : P.normalizedInductionSmooth σ x) (L : Q.normalizedInductionSmooth (w.act σ) y →ₗ[ℂ] ℂ)
    (hL : Continuous[Q.smoothInductionTopology (w.act σ) y, inferInstance] L) :
    IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) (smoothPictureCoefficient x y U F L)
      (a.normalizedDomain H c) := by
  have hm := (P.wallEval_meromorphic hc hH).mul (a.meromorphic_smooth_saturatedValue hσ hw F L hL)
  refine hm.enlarge_scalar subset_union_left (a.isOpen_normalizedDomain hH hc) ?_ ?_
  · exact differentiableOn_smoothPictureCoefficient (A := U) (p := id) (q := w.parameter)
      hσ (fun g => hσ (w.levi g)) differentiable_id w.parameterEquiv.differentiable
      (fun t _ => a.continuous_normalized hσ hw hu t)
      (fun H' D => isHolomorphicOn_iff_differentiableOn_scalar.mp
        (a.meromorphic_normalized hH hc hσ hw hu H' y D).2.2.1) F L hL
  · intro t ht
    simp only [smoothPictureCoefficient, a.normalized_eq_scaled hH hσ hw hu ht.1 ht.2,
      inPicture_smul, map_smul, smul_eq_mul, Pi.mul_apply]

/-- Package the regularization for composition in the meromorphic product calculus. -/
def normalizedFamily (hH : H ≠ 0) (hc : ∀ z, MeromorphicAt c z)
    (hσ : σ.IsUnitary) (hw : w.HeightAlong H)
    (hu : Wall.Regularizes (P.wallEval H) (fun t => c (t H) • a.saturatedValue hσ hw t) U)
    (x : P.ComplexDual) : w.MeromorphicFamily σ x where
  regular := a.normalizedDomain H c
  op := U
  mero := fun F _ L => a.meromorphic_normalized hH hc hσ hw hu F _ L

theorem normalizedFamily_agrees (x : P.ComplexDual) :
    (a.normalizedFamily hH hc hσ hw hu x).Agrees
      ((a.family x).scale (P.wallEval_meromorphic hc hH)) := by
  rintro t ⟨-, ht, hr⟩ F _
  change inPicture _ _ (U t) F = inPicture _ _ (c (t H) • a.value t) F
  rw [a.normalized_eq_scaled hH hσ hw hu ht (a.domain_subset_wallDomain H hr),
    a.saturatedValue_eq hσ hw hr]

theorem regularAt_normalizedFamily (x : P.ComplexDual) (hν : (ν H).re = 0) :
    (a.normalizedFamily hH hc hσ hw hu x).RegularAt ν :=
  MeromorphicFamily.regularAt_of_mem (Or.inr hν) (a.continuous_normalized hσ hw hu ν)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.Continuation
