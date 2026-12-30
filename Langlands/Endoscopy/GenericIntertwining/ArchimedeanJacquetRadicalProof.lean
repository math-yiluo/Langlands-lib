import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetRadicalStatement
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanJacquetIntegrationProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCellMeasure

/-! # Integration by parts in the weighted Jacquet integral -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive _root_.MeasureTheory Module
open scoped _root_.Topology

universe u v b

namespace RadicalTransfer

private theorem integral_deriv_zero {N : Type v} [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] [MeasurableSpace N] [BorelSpace N] [SecondCountableTopology N]
    (μ : Measure N) [SFinite μ] [μ.IsMulLeftInvariant] (a : ℝ → N) (ha : Continuous a)
    (ha' : ∀ s t, a (s + t) = a s * a t) (H D : N → ℂ)
    (hH : Integrable H μ) (hD : Integrable D μ) (hc : Continuous D)
    (hd : ∀ n, HasDerivAt (fun t => H (a t * n)) (D n) 0) :
    (∫ n, D n ∂μ) = 0 := by
  have ht (t : ℝ) (n : N) : HasDerivAt (fun s => H (a s * n)) (D (a t * n)) t := by
    have e := hd (a t * n)
    rw [← sub_self t] at e
    simpa only [← mul_assoc, ← ha', sub_add_cancel] using e.comp_sub_const t t
  let J := Set.Ioc (0 : ℝ) 1
  have hi : Integrable (Function.uncurry fun t n => D (a t * n)) ((volume.restrict J).prod μ) := by
    have hc' : Continuous (Function.uncurry fun t n => D (a t * n)) :=
      hc.comp ((ha.comp continuous_fst).mul continuous_snd)
    apply (integrable_prod_iff hc'.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall (fun t =>
      (measurePreserving_mul_left μ (a t)).integrable_comp_of_integrable hD), ?_⟩
    change Integrable (fun t => ∫ n, (fun m => ‖D m‖) (a t * n) ∂μ) (volume.restrict J)
    simp_rw [integral_mul_left_eq_self (fun m => ‖D m‖)]
    exact integrable_const _
  have hft (n : N) : (∫ t in J, D (a t * n)) = H (a 1 * n) - H (a 0 * n) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => ht t n)
    exact (hc.comp (ha.mul continuous_const)).intervalIntegrable _ _
  have hiH (t : ℝ) : Integrable (fun n => H (a t * n)) μ :=
    (measurePreserving_mul_left μ (a t)).integrable_comp_of_integrable hH
  have h := integral_integral_swap hi
  simp_rw [integral_mul_left_eq_self D, hft] at h
  rw [integral_sub (hiH _) (hiH _), integral_mul_left_eq_self, integral_mul_left_eq_self,
    sub_self, setIntegral_const] at h
  simpa [J, Real.volume_real_Ioc] using h

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  {R : RealReductiveGroup 𝔸 G} {B P : ParabolicPair R} {U : Subgroup G}
  {c : JacquetCell U} {χ : U →* ℂˣ} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {η : Dual ℂ σ.Space} {y : P.ComplexDual} {X : R.lieAlgebra}

private theorem flow (hc : GenericCell B P c χ) (hX : (X : 𝔸) ∈ P.oppositePair.nilradical) :
    ∃ (a : ℝ → c.domain) (z : ℂ), Continuous a ∧ (∀ s t, a (s + t) = a s * a t) ∧
      (∀ t, (a t : G) = c.long * R.exp (t • X) * c.long⁻¹) ∧
      ∀ t, (χ (Subgroup.inclusion c.le (a t)) : ℂ) = Complex.exp (t * z) := by
  have hm (t : ℝ) : c.long * R.exp (t • X) * c.long⁻¹ ∈ c.domain := by
    rw [c.mem_domain, hc.opposite, P.coverNbar_id,
      show c.long⁻¹ * (c.long * R.exp (t • X) * c.long⁻¹) * c.long = R.exp (t • X) by group]
    exact P.oppositePair.exp_mem_nilradicalSubgroup (P.oppositePair.nilradical.smul_mem t hX)
  let a (t : ℝ) : c.domain := ⟨_, hm t⟩
  have hclosed : IsClosed (U : Set G) := by
    have he : (U : Set G) = (fun g => c.long⁻¹ * g * c.long) ⁻¹'
        (B.nilradicalSubgroup : Set G) := by
      ext g
      change g ∈ U ↔ c.long⁻¹ * g * c.long ∈ B.nilradicalSubgroup
      rw [← hc.radical, show c.long * (c.long⁻¹ * g * c.long) * c.long⁻¹ = g by group]
    rw [he]
    exact B.isClosed_nilradicalSubgroup.preimage (by fun_prop)
  obtain ⟨l, hl, _⟩ := R.subgroupCharacterDifferential U χ hclosed hc.continuous hc.unitary
  refine ⟨a, l (R.adjoint c.long X) * Complex.I, ?_, ?_, fun _ => rfl, ?_⟩
  · exact ((continuous_const.mul (R.continuous_exp.comp
      (continuous_id.smul continuous_const))).mul continuous_const).subtype_mk hm
  · intro s t
    apply Subtype.ext
    simp only [a, Subgroup.coe_mul, R.exp_add_smul]
    group
  · intro t
    have h (s : ℝ) : (Subgroup.inclusion c.le (a s) : G) = R.exp (s • R.adjoint c.long X) := by
      rw [← map_smul, R.exp_adjoint_apply]
      rfl
    simpa only [mul_assoc] using
      (hl (R.adjoint c.long X) (fun s => Subgroup.inclusion c.le (a s)) h).1 t

omit [MeasurableSpace G] in
private theorem derivative_value (hu : σ.IsUnitary)
    (hη : Continuous[P.smoothInductionTopology σ y, inferInstance]
      (fun H : P.normalizedInductionSmooth σ y => η (H.val 1)))
    (X : R.lieAlgebra) (F : P.normalizedInductionSmooth σ y) (g : G) :
    HasDerivAt (fun s : ℝ => η (F.val (g * R.exp (s • (-X)))))
      (η ((indDerivative σ y X (Ind P σ y g⁻¹ F)).val 1)) 0 := by
  let J : Dual ℂ (P.normalizedInductionSmooth σ y) := {
    toFun H := η (H.val 1)
    map_add' H K := map_add η (H.val 1) (K.val 1)
    map_smul' r H := map_smul η r (H.val 1) }
  let L : StrongDual ℂ (P.smoothInductionFrechet σ y hu).Space := ⟨J, hη⟩
  have h := (P.hasLieDerivative_smoothInduction σ y hu X (Ind P σ y g⁻¹ F)).hasDerivAt L 1
  simp only [one_mul, map_one] at h
  change HasDerivAt (fun s : ℝ => η (F.val ((g⁻¹)⁻¹ * ((R.exp (s • X))⁻¹ * 1))))
    (η ((indDerivative σ y X (Ind P σ y g⁻¹ F)).val 1)) 0 at h
  simpa only [smul_neg, R.exp_neg, inv_inv, mul_one] using h

private theorem continuous_diff (hc : GenericCell B P c χ) (hu : σ.IsUnitary)
    (hη : Continuous[P.smoothInductionTopology σ y, inferInstance]
      (fun H : P.normalizedInductionSmooth σ y => η (H.val 1)))
    (F : P.normalizedInductionSmooth σ y) (X : R.lieAlgebra)
    {f d : G → ℂ} (hf : Continuous f) (hd : Continuous d) :
    Continuous (fun n => tangentCell c χ η F f X n - weightedCell c χ η F d n) := by
  let : TopologicalSpace (P.normalizedInductionSmooth σ y) := P.smoothInductionTopology σ y
  let g (n : c.domain) := n.val⁻¹ * c.long
  have hg : Continuous g := continuous_subtype_val.inv.mul continuous_const
  have ht : Continuous (fun n => Ind P σ y (g n)⁻¹ F) :=
    (P.continuous_smoothInductionTranslation σ y hu).comp (hg.inv.prodMk continuous_const)
  have he : Continuous (fun n => η (F.val (g n))) := by
    refine (hη.comp ht).congr fun n => ?_
    change η (F.val (((g n)⁻¹)⁻¹ * 1)) = _
    rw [inv_inv, mul_one]
  have hψ : Continuous (fun n => (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹) :=
    (hc.continuous.comp (continuous_subtype_val.subtype_mk _)).inv₀ (fun _ => Units.ne_zero _)
  exact ((hf.comp hg).mul ((hη.comp ((continuous_indDerivative σ y X).comp ht)).mul hψ)).sub
    ((hd.comp hg).mul (he.mul hψ))

private theorem weighted_deriv (hu : σ.IsUnitary)
    (hη : Continuous[P.smoothInductionTopology σ y, inferInstance]
      (fun H : P.normalizedInductionSmooth σ y => η (H.val 1)))
    (F : P.normalizedInductionSmooth σ y) (a : ℝ → c.domain) (z : ℂ)
    (ha : ∀ t, (a t : G) = c.long * R.exp (t • X) * c.long⁻¹)
    (hχ : ∀ t, (χ (Subgroup.inclusion c.le (a t)) : ℂ) = Complex.exp (t * z))
    {f f' : G → ℂ} (hf : ∀ g, HasDerivAt (fun s : ℝ => f (g * R.exp (s • (-X)))) (f' g) 0)
    (n : c.domain) : HasDerivAt (fun s => weightedCell c χ η F f (a s * n))
      (tangentCell c χ η F f X n - weightedCell c χ η F (z • f - f') n) 0 := by
  let g := n.val⁻¹ * c.long
  let q := (χ (Subgroup.inclusion c.le n) : ℂ)⁻¹
  have he (s : ℝ) : ((a s * n).val)⁻¹ * c.long = g * R.exp (s • (-X)) := by
    rw [Subgroup.coe_mul, ha, smul_neg, R.exp_neg]
    unfold g
    group
  have hq (s : ℝ) : (χ (Subgroup.inclusion c.le (a s * n)) : ℂ)⁻¹ =
      Complex.exp (-(s : ℂ) * z) * q := by
    rw [map_mul, map_mul, Units.val_mul, hχ, mul_inv, neg_mul, Complex.exp_neg]
  have hz : HasDerivAt (fun s : ℝ => -(s : ℂ) * z) (-z) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).ofReal_comp.neg.mul_const z)
  have h := (hf g).mul ((derivative_value hu hη X F g).mul (hz.cexp.mul_const q))
  unfold weightedCell integrand tangentCell
  simp_rw [he, hq]
  convert h using 1
  simp only [zero_smul, R.exp_zero, mul_one, Complex.ofReal_zero, neg_zero, zero_mul,
    Complex.exp_zero, one_mul, Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, g, q]
  ring

end RadicalTransfer

open RadicalTransfer

/-- The character frequency times the original weight minus the derivative
along the direction `-X` gives the transferred weight. -/
theorem jacquetRadicalTransfer : JacquetRadicalTransfer.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R B P U c χ hc X hX f hf
  obtain ⟨a, z, hca, hmul, ha, hχ⟩ := flow hc hX
  obtain ⟨f', hf', hder⟩ := (R.isRightDerivClosed_adCoeffAlgebra f hf).2 (-X)
  simp only [RealReductiveGroup.coverOneParameter, ParabolicPair.oneParameterLift_id_apply] at hder
  have hd := R.adCoeffAlgebra.sub_mem (R.adCoeffAlgebra.smul_mem hf z) hf'
  refine ⟨_, hd, ?_⟩
  intro σ η y F hu hη hi hj hk
  have := R.secondCountableTopology
  have : SecondCountableTopology c.domain :=
    inferInstanceAs (SecondCountableTopology ↥(c.domain : Set G))
  have := c.haar
  have := sFinite_of_opposite hc.opposite
  have h := integral_deriv_zero c.μ a hca hmul _ _ hi (hk.sub hj)
    (continuous_diff hc hu hη F X (R.continuous_of_mem_adCoeffAlgebra hf)
      (R.continuous_of_mem_adCoeffAlgebra hd)) (weighted_deriv hu hη F a z ha hχ hder)
  exact sub_eq_zero.mp ((integral_sub hk hj).symm.trans h)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
