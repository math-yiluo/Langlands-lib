import Langlands.Endoscopy.GenericIntertwining.ArchimedeanContinuation
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPairing
import Langlands.Representation.RealReductive.SmoothInductionFrechet
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Continuity of integrated forms from absolute convergence on every vector -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Filter MeasureTheory _root_.Topology
open scoped ENNReal _root_.Topology Uniformity

variable {E X : Type*} [AddCommGroup E] [Module ℂ E] [MeasurableSpace X]
    {μ : Measure X} (K : X → Module.Dual ℂ E) (hi : ∀ v, Integrable (fun x => K x v) μ)

/-- The integral of the absolute value as a seminorm on test vectors. -/
def integralSeminorm : Seminorm ℂ E :=
  Seminorm.ofSMulLE (fun v => ∫ x, ‖K x v‖ ∂μ) (by simp)
    (by
      intro v w
      rw [← integral_add (hi v).norm (hi w).norm]
      exact integral_mono (hi (v+w)).norm ((hi v).norm.add (hi w).norm)
        (fun x => by simp only [map_add]; exact norm_add_le _ _))
    (by
      intro a v
      simp only [map_smul, norm_smul, integral_const_mul, le_refl])

variable [TopologicalSpace E] [FirstCountableTopology E]

include hi in
theorem integralSeminorm_continuous [BarrelledSpace ℂ E] (hc : ∀ x, Continuous (K x)) :
    Continuous (integralSeminorm K hi) := by
  apply Seminorm.continuous_of_lowerSemicontinuous
  intro v a ha
  by_cases hn : a < 0
  · exact Eventually.of_forall fun w => hn.trans_le (apply_nonneg (integralSeminorm K hi) w)
  have eq (w : E) : ENNReal.ofReal (integralSeminorm K hi w) = ∫⁻ x, ‖K x w‖ₑ ∂μ :=
    ofReal_integral_norm_eq_lintegral_enorm (hi w)
  have ht : ENNReal.ofReal a < liminf (fun w => ∫⁻ x, ‖K x w‖ₑ ∂μ) (𝓝 v) := by
    refine lt_of_lt_of_le ?_ (lintegral_liminf_le' (f := fun w x => ‖K x w‖ₑ)
      (fun w => (hi w).aestronglyMeasurable.enorm))
    have hlim (x : X) : liminf (fun w => ‖K x w‖ₑ) (𝓝 v) = ‖K x v‖ₑ :=
      ((hc x).continuousAt.enorm.tendsto).liminf_eq
    simp only [hlim, ← eq]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (not_lt.mp hn)).mpr ha
  filter_upwards [eventually_lt_of_lt_liminf ht] with w hw
  rw [← eq] at hw
  exact lt_of_not_ge fun he => hw.not_ge (ENNReal.ofReal_le_ofReal he)

include hi in
theorem continuous_integrated_form [BarrelledSpace ℂ E] [IsTopologicalAddGroup E]
    (hc : ∀ x, Continuous (K x)) (L : Module.Dual ℂ E)
    (hL : ∀ v, (∫ x, K x v ∂μ) = L v) : Continuous L := by
  have ht := (integralSeminorm_continuous K hi hc).continuousAt (x := (0 : E))
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := integralSeminorm K hi) (fun v => norm_nonneg _) (fun v => ?_) ?_
  · rw [← hL]
    exact norm_integral_le_integral_norm _
  · simpa only [ContinuousAt, map_zero] using ht

open Langlands.RealReductive

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : ℂ → P.ComplexDual}
  {U : Subgroup G} {χ : U →* ℂˣ}

/-- The smooth topology itself presents the smooth induction for unitary data. -/
def smoothPresentation (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (x : P.ComplexDual) (hσ : σ.IsUnitary) : Presentation σ x where
  ρ := P.smoothInductionFrechet σ x hσ
  project := LinearMap.id
  onto := Function.surjective_id
  compact _ _ := rfl

variable [MeasurableSpace G] {c : JacquetCell U} {ω : Module.Dual ℂ σ.Space}
    {D A : Set ℂ} {Ω : ∀ z, Whittaker.functionals U χ (Ind P σ (ν z))}

/-- At each point of the Jacquet cell we require only continuity after
evaluating the inducing functional on the smooth section. -/
theorem Continues.continuous_project (h : Continues c χ σ ν ω Ω D A)
    (p : Presentation σ (ν 0))
    (hω : ∀ n : c.domain, Continuous (fun v => ω ((p.project v).val (n.val⁻¹ * c.long)))) :
    Continuous (fun v => (Ω 0).val (p.project v)) := by
  let : (𝓤 p.ρ.Space).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : BaireSpace p.ρ.Space := BaireSpace.of_completelyPseudoMetrizable
  let L : ℂ → Module.Dual ℂ p.ρ.Space := fun z => (fixedForm σ ν Ω z).comp p.project
  have ha : ∀ v, AnalyticOnNhd ℂ (fun z => L z v) D :=
    fun v => h.fixedForm_analytic (p.project v)
  have hA : ContinuousForms L A := by
    intro z hz
    let k : c.domain → Module.Dual ℂ p.ρ.Space := fun n =>
      { toFun := fun v => integrand c χ ω (flatTransport σ (ν 0) (ν z) (p.project v)) n
        map_add' := by
          intro v w
          simp only [integrand, flatTransport_apply, map_add, Submodule.coe_add, Pi.add_apply,
            add_mul]
        map_smul' := by
          intro a v
          simp only [integrand, flatTransport_apply, map_smul, Submodule.coe_smul_of_tower,
            Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
          ring }
    refine continuous_integrated_form k
      (fun v => (h.integral z hz (flatTransport σ (ν 0) (ν z) (p.project v))).1)
      (fun n => ?_) (L z) (fun v => (h.integral z hz _).2)
    simp only [k, LinearMap.coe_mk, AddHom.coe_mk, integrand, flatTransport_apply, map_smul,
      smul_eq_mul]
    exact (continuous_const.mul (hω n)).mul continuous_const
  have h₀ := hA.propagate h.openRegion h.nonempty h.region h.openSet h.connected ha 0 h.zero
  have he : ⇑(L 0) = fun v => (Ω 0).val (p.project v) := by
    funext v
    change (Ω 0).val (flatTransport σ (ν 0) (ν 0) (p.project v)) = _
    rw [flatTransport_self]
  rwa [he] at h₀

theorem Continues.continuous (h : Continues c χ σ ν ω Ω D A)
    (hσ : σ.IsUnitary)
    (hω : ∀ n : c.domain, Continuous[P.smoothInductionTopology σ (ν 0), inferInstance]
      (fun F : P.normalizedInductionSmooth σ (ν 0) => ω (F.val (n.val⁻¹ * c.long)))) :
    Continuous[P.smoothInductionTopology σ (ν 0), inferInstance] (Ω 0).val :=
  h.continuous_project (smoothPresentation σ (ν 0) hσ) hω

theorem Continues.continuous_of_one (h : Continues c χ σ ν ω Ω D A)
    (hσ : σ.IsUnitary)
    (hω : Continuous[P.smoothInductionTopology σ (ν 0), inferInstance]
      (fun F : P.normalizedInductionSmooth σ (ν 0) => ω (F.val 1))) :
    Continuous[P.smoothInductionTopology σ (ν 0), inferInstance] (Ω 0).val := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (ν 0)) := P.smoothInductionTopology σ (ν 0)
  apply h.continuous hσ
  intro n
  let g := n.val⁻¹ * c.long
  have ht : Continuous (fun F => Ind P σ (ν 0) g⁻¹ F) :=
    (P.continuous_smoothInductionTranslation σ (ν 0) hσ).comp
      (continuous_const.prodMk continuous_id)
  have hc := hω.comp ht
  change Continuous (fun F : P.normalizedInductionSmooth σ (ν 0) => ω (F.val ((g⁻¹)⁻¹ * 1))) at hc
  rw [inv_inv, mul_one] at hc
  exact hc

theorem Continues.continuous_of_hilbert (h : Continues c χ σ ν ω Ω D A)
    (hσ : σ.IsUnitary) (hω : Continuous ω) :
    Continuous[P.smoothInductionTopology σ (ν 0), inferInstance] (Ω 0).val := by
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ (ν 0)) := P.smoothInductionTopology σ (ν 0)
  apply h.continuous_of_one hσ
  have he := (P.continuous_smoothInduction_iff_joint σ (ν 0) hσ (f := id)).mp continuous_id []
  exact hω.comp (he.comp (continuous_id.prodMk (continuous_const (y := (1 : G)))))

theorem Continues.continuous_of_finiteDimensional [FiniteDimensional ℂ σ.Space]
    (h : Continues c χ σ ν ω Ω D A) (hσ : σ.IsUnitary) :
    Continuous[P.smoothInductionTopology σ (ν 0), inferInstance] (Ω 0).val :=
  h.continuous_of_hilbert hσ ω.continuous_of_finiteDimensional

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
