import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetWordStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetWeightProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRegularEvaluation
import Langlands.Representation.RealReductive.RegularTraceContraction

/-! # Derived forms, evaluation and adjoint polynomial bounds -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean _root_.MeasureTheory Module Filter
open scoped _root_.Topology
open private derivative_one from Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvaluation

universe u v b

namespace JacquetWord

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private theorem span_continuous {π : FrechetRepresentation.{v,b} G} {ω : Dual ℂ π.Space}
    (hω : IsContinuousOnSmoothVectorsFrechet R π
      (ω.comp (smoothVectorsFrechet R π).subtype))
    (ℓ : Dual ℂ (smoothVectorsFrechet R π))
    (hℓ : ℓ ∈ Submodule.span ℂ (Set.range fun w : List R.lieAlgebra =>
      ω.comp (iteratedLieDerivativeSmooth (R := R) (π := π) w))) :
    IsContinuousOnSmoothVectorsFrechet R π ℓ := by
  classical
  obtain ⟨q,hq,S,C,hC⟩ := hω
  refine ⟨q,hq,?_⟩
  suffices ∃ (T : Finset (List R.lieAlgebra)) (A : ℝ), 0 ≤ A ∧
      ∀ v : smoothVectorsFrechet R π,
        ‖ℓ v‖ ≤ A * ∑ w ∈ T, q (iteratedLieDerivativeFrechet R π w v) by
    obtain ⟨T,A,_,h⟩ := this
    exact ⟨T,A,h⟩
  induction hℓ using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w,rfl⟩ := h
    let e : List R.lieAlgebra ↪ List R.lieAlgebra :=
      ⟨(· ++ w), fun _ _ h => List.append_cancel_right h⟩
    refine ⟨S.map e, |C|, abs_nonneg _, fun v => ?_⟩
    rw [Finset.sum_map]
    have H := hC ⟨_,iteratedLieDerivativeFrechet_mem v.2 w⟩
    refine H.trans ?_
    change _ ≤ |C| * ∑ t ∈ S, q (iteratedLieDerivativeFrechet R π (t ++ w) v)
    simp only [iteratedLieDerivativeFrechet_append]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (Finset.sum_nonneg fun _ _ => apply_nonneg q _)
  | zero => exact ⟨∅, 0, le_rfl, by simp⟩
  | add f g _ _ ihf ihg =>
    obtain ⟨S,A,hA,hf⟩ := ihf
    obtain ⟨T,B,hB,hg⟩ := ihg
    refine ⟨S ∪ T,A+B,add_nonneg hA hB,fun v => ?_⟩
    rw [LinearMap.add_apply, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((hf v).trans ?_) ((hg v).trans ?_))
    · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_left (fun _ _ _ => apply_nonneg _ _)) hA
    · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.subset_union_right (fun _ _ _ => apply_nonneg _ _)) hB
  | smul z f _ ih =>
    obtain ⟨S,A,hA,hf⟩ := ih
    refine ⟨S,‖z‖ * A,mul_nonneg (norm_nonneg _) hA,fun v => ?_⟩
    rw [LinearMap.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf v) (norm_nonneg _)

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {ω η θ : Dual ℂ σ.Space} {y : P.ComplexDual}

/-- Directional differentiation in the zero Levi evaluated at the identity. -/
theorem append_eval {w : List P.zeroLevi.lieAlgebra} {X : P.zeroLevi.lieAlgebra}
    (hη : η.comp (smoothVectorsFrechet P.zeroLevi σ.toFrechet).subtype =
      ω.comp (iteratedLieDerivativeSmooth (R := P.zeroLevi) (π := σ.toFrechet) w))
    (hθ : θ.comp (smoothVectorsFrechet P.zeroLevi σ.toFrechet).subtype =
      ω.comp (iteratedLieDerivativeSmooth (R := P.zeroLevi) (π := σ.toFrechet) (w ++ [X])))
    (F : P.normalizedInductionSmooth σ y) :
    θ (F.val 1) = η ((indDerivative σ y (P.zeroLeviLieMap zeroLeviLieAlgebra X) F).val 1) := by
  have hv := smooth_eval_one F
  have h := LinearMap.congr_fun hθ ⟨_,hv⟩
  change θ (F.val 1) = ω (iteratedLieDerivativeFrechet P.zeroLevi σ.toFrechet (w ++ [X]) (F.val 1)) at h
  have h' := h.trans (congrArg ω
    (iteratedLieDerivativeFrechet_append (R := P.zeroLevi) (π := σ.toFrechet) w [X] (F.val 1)))
  have k := LinearMap.congr_fun hη ⟨_,lieDerivativeFrechet_mem hv X⟩
  refine h'.trans (k.symm.trans ?_)
  exact congrArg η (derivative_one X F).lieDerivativeFrechet_eq

private theorem coord (X : R.lieAlgebra) (i : Fin (finrank ℝ R.lieAlgebra)) :
    (fun g : G => (R.regularTraceBasis.coord i (R.adjoint g X) : ℂ)) ∈ R.adCoeffAlgebra := by
  convert R.adCoeff_mem_adCoeffAlgebra (X : 𝔸) (R.regularTraceDual i : 𝔸) using 1
  funext g
  rw [Basis.coord_apply, ← R.regularTraceDual_spec, R.lieAlgebraTraceForm_comm,
    R.lieAlgebraTraceForm_apply, R.coe_adjoint_apply, R.adCoeff_apply, R.ad_apply]
  rfl

variable [MeasurableSpace G] {U : Subgroup G} {c : JacquetCell U} {χ : U →* ℂˣ}

private theorem step (hu : σ.IsUnitary) (X : R.lieAlgebra)
    (he : ∀ y : P.ComplexDual, ∀ F : P.normalizedInductionSmooth σ y,
      θ (F.val 1) = η ((indDerivative σ y X F).val 1))
    (hi : ∀ f ∈ R.adCoeffAlgebra, ∃ r : ℝ, ∀ y ∈ P.positiveConeTranslate r,
      ∀ F : P.normalizedInductionSmooth σ y,
        Integrable (fun n : c.domain => f (n.val⁻¹ * c.long) * integrand c χ η F n) c.μ)
    (f : G → ℂ) (hf : f ∈ R.adCoeffAlgebra) :
    ∃ r : ℝ, ∀ y ∈ P.positiveConeTranslate r, ∀ F : P.normalizedInductionSmooth σ y,
      Integrable (fun n : c.domain => f (n.val⁻¹ * c.long) * integrand c χ θ F n) c.μ := by
  let b := R.regularTraceBasis
  let a (i : Fin (finrank ℝ R.lieAlgebra)) (g : G) := (b.coord i (R.adjoint g X) : ℂ)
  have h : ∀ᶠ r : ℝ in atTop, ∀ i, ∀ y ∈ P.positiveConeTranslate r,
      ∀ F : P.normalizedInductionSmooth σ y, Integrable (fun n : c.domain =>
        (f * a i) (n.val⁻¹ * c.long) * integrand c χ η F n) c.μ := by
    apply eventually_all.mpr
    intro i
    obtain ⟨s,hs⟩ := hi (f * a i) (R.adCoeffAlgebra.mul_mem hf (coord X i))
    filter_upwards [eventually_ge_atTop s] with r hr y hy
    exact hs y fun α hα H hH => hr.trans_lt (hy α hα H hH)
  obtain ⟨r,hr⟩ := h.exists
  refine ⟨r,fun y hy F => ?_⟩
  refine (integrable_finsetSum Finset.univ (fun i _ =>
    hr i y hy (indDerivative σ y (b i) F))).congr (Eventually.of_forall fun n => ?_)
  let g := n.val⁻¹ * c.long
  have eval (H : P.normalizedInductionSmooth σ y) : (Ind P σ y g⁻¹ H).val 1 = H.val g := by
    change H.val ((g⁻¹)⁻¹ * 1) = _
    rw [inv_inv, mul_one]
  have h := he y (Ind P σ y g⁻¹ F)
  rw [eval, indDerivative_translate hu, eval, indDerivative_expand hu y b] at h
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, map_sum, map_smul, smul_eq_mul] at h
  change ∑ i, (f * a i) g * (η ((indDerivative σ y (b i) F).val g) * _) =
    f g * (θ (F.val g) * _)
  rw [h, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.mul_apply, a, mul_assoc]

end JacquetWord

open JacquetWord

theorem jacquetWordBounds : JacquetWordBounds.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R P U c χ σ ω s hc hu hw hi D
  refine ⟨span_continuous hw.continuous, ?_⟩
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    intro η hη
    have he {y : P.ComplexDual} (F : P.normalizedInductionSmooth σ y) (g : G) :
        η (F.val g) = ω (F.val g) := LinearMap.congr_fun hη ⟨_,smooth_eval F g⟩
    refine ⟨?_, fun f hf => ?_⟩
    · intro y
      let : TopologicalSpace ↥(P.normalizedInductionSmooth σ y) := P.smoothInductionTopology σ y
      exact (hw.continuous_eval y).congr fun F => (he F 1).symm
    obtain ⟨r,hr⟩ := jacquetWeightIntegrability P c χ σ ω s hc hi f hf
    refine ⟨r, fun y hy F => (hr y hy F).congr (Eventually.of_forall fun n => ?_)⟩
    simp only [integrand, he F]
  | append_singleton w X ih =>
    intro θ hθ
    obtain ⟨η,hη⟩ := (D w).exists_extend
    obtain ⟨hcont,hint⟩ := ih η hη
    let Y := P.zeroLeviLieMap zeroLeviLieAlgebra X
    have he (y : P.ComplexDual) (F : P.normalizedInductionSmooth σ y) :
        θ (F.val 1) = η ((indDerivative σ y Y F).val 1) :=
      append_eval (ω := ω) (w := w) (X := X) hη hθ F
    refine ⟨?_,step hu Y he hint⟩
    intro y
    let : TopologicalSpace ↥(P.normalizedInductionSmooth σ y) := P.smoothInductionTopology σ y
    exact ((hcont y).comp (continuous_indDerivative σ y Y)).congr fun F => (he y F).symm

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
