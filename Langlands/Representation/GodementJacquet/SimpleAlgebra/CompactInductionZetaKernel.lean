import Langlands.Representation.Induction.CompactQuotientSmoothDuality
import Langlands.Representation.CompactCoefficient.FixedVectorsFiniteDimensional

/-! # A compact kernel for the coefficients of a smooth induction -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open Langlands.Induction Langlands.Hecke
open Langlands.Induction.FiniteProductTensorBijective

universe uG uM uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {M : Type uM} [Group M] [TopologicalSpace M]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable (P : Subgroup G) (σ : Representation ℂ M V) (τ : Representation ℂ P V)
variable (K : OpenSubgroup G) [MeasurableSpace K]

/-- The locally constant compact kernel of a smooth functional on the induction.
The values are smooth functionals on the inducing vector space for the Levi action. -/
def HasCompactInductionZetaKernel (μK : Measure K) (ℓ : SmoothDual (smoothInduced P τ)) : Prop :=
  ∃ D : K → SmoothDual σ, IsLocallyConstant D ∧
    ∀ v : SmoothFunctions P τ, smoothDualPairing (smoothInduced P τ) ℓ v =
      ∫ k : K, smoothDualPairing σ (D k) (eval P τ v (k : G)) ∂μK

variable {P σ τ K}

omit [MeasurableSpace K] in
private theorem finite_compact_cover (hK : IsCompact (K : Set G)) (J : OpenSubgroup G) :
    ∃ S : Finset K, ∀ k : K, ∃ i ∈ S, ∃ j : J, (k : G) = (i : G) * (j : G) := by
  let U := fun i : K => (fun j : G => (i : G) * j) '' (J : Set G)
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U
    (fun i => isOpenMap_mul_left (i : G) _ J.isOpen) (by
      intro g hg
      exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, 1, J.one_mem, mul_one _⟩)
  refine ⟨S, fun k => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hS k.property)
  obtain ⟨hiS, j, hj, hjk⟩ := Set.mem_iUnion.mp hi
  exact ⟨i, hiS, ⟨j, hj⟩, hjk.symm⟩

omit [MeasurableSpace K] in
private theorem fixedDual_sum_evaluations (hK : IsCompact (K : Set G))
    (hPK : ∀ g : G, ∃ (p : P) (k : K), g = (p : G) * (k : G))
    (J : OpenSubgroup G) (hJ : IsCompact (J : Set G)) (hP : IsClosed (P : Set G))
    (hLift : ∀ (H : OpenSubgroup P), IsCompact (H : Set P) →
      ∀ φ : Module.Dual ℂ (fixedVectors τ H.toSubgroup),
        ∃ d : SmoothDual σ, ∀ w : fixedVectors τ H.toSubgroup, smoothDualPairing σ d w = φ w)
    (φ : Module.Dual ℂ (fixedVectors (smoothInduced P τ) J.toSubgroup)) :
    ∃ (S : Finset K) (d : S → SmoothDual σ), ∀ v : fixedVectors (smoothInduced P τ) J.toSubgroup,
      φ v = ∑ i : S, smoothDualPairing σ (d i) (eval P τ v.1 (i.val : G)) := by
  classical
  obtain ⟨S, hS⟩ := finite_compact_cover hK J
  let W : S → Type uV := fun i => fixedVectors τ (conjOpenSubgroup P J (i.val : G)).toSubgroup
  let E : fixedVectors (smoothInduced P τ) J.toSubgroup →ₗ[ℂ] (∀ i : S, W i) :=
    LinearMap.pi fun i => pointEvaluation P τ J (i.val : G)
  have hE : Function.Injective E := by
    intro v w h
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext g
    obtain ⟨p, k, hk⟩ := hPK g
    obtain ⟨i, hi, j, hj⟩ := hS k
    have H := congrArg Subtype.val (congrFun h (⟨i, hi⟩ : S))
    change eval P τ v.1 (i : G) = eval P τ w.1 (i : G) at H
    change eval P τ v.1 g = eval P τ w.1 g
    rw [hk, hj, ← mul_assoc, eval_mul_of_mem_fixedVectors P τ J.toSubgroup v.2,
      eval_mul_of_mem_fixedVectors P τ J.toSubgroup w.2, eval_covariant,
      eval_covariant, H]
  obtain ⟨L, hL⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hE)
  let C := φ.comp L
  let Cᵢ (i : S) : Module.Dual ℂ (W i) := C.comp (LinearMap.single ℂ W i)
  have hc (i : S) := hLift (conjOpenSubgroup P J (i.val : G))
    (isCompact_conjOpenSubgroup P hP J hJ (i.val : G)) (Cᵢ i)
  choose d hd using hc
  refine ⟨S, d, fun v => ?_⟩
  have hsum : (∑ i : S, LinearMap.single ℂ W i (E v i)) = E v := by
    funext i
    simp [LinearMap.single_apply]
  have hLv : L (E v) = v := LinearMap.congr_fun hL v
  calc
    φ v = C (E v) := by change φ v = φ (L (E v)); rw [hLv]
    _ = C (∑ i : S, LinearMap.single ℂ W i (E v i)) := congrArg C hsum.symm
    _ = ∑ i : S, Cᵢ i (E v i) := _root_.map_sum C _ _
    _ = _ := Finset.sum_congr rfl fun i _ => (hd i (E v i)).symm

variable [MeasurableSpace G] [BorelSpace G] [BorelSpace K]
variable (μG : Measure G) [μG.IsHaarMeasure]
variable (μK : Measure K) [μK.IsHaarMeasure] [μK.IsMulRightInvariant]

include μG in
/-- The kernel exists when fixed-vector functionals on the inducing space lift to smooth
Levi functionals. Evaluation on finitely many compact representatives controls each fixed level. -/
theorem hasCompactInductionZetaKernel_of_fixedLift
    (hK : IsCompact (K : Set G)) (hP : IsClosed (P : Set G))
    (hPK : ∀ g : G, ∃ (p : P) (k : K), g = (p : G) * (k : G))
    (hLift : ∀ (H : OpenSubgroup P), IsCompact (H : Set P) →
      ∀ φ : Module.Dual ℂ (fixedVectors τ H.toSubgroup),
        ∃ d : SmoothDual σ, ∀ w : fixedVectors τ H.toSubgroup, smoothDualPairing σ d w = φ w)
    (ℓ : SmoothDual (smoothInduced P τ)) : HasCompactInductionZetaKernel P σ τ K μK ℓ := by
  classical
  let : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup K.toSubgroup)
  let ρ := smoothInduced P τ
  let hρ := smoothInduced_smooth P τ
  let ℓ₀ := smoothDualPairing ρ ℓ
  obtain ⟨J₀, hJ₀⟩ := ℓ.property
  let J := J₀ ⊓ K
  have hJK : J ≤ K := inf_le_right
  have hJ : IsCompact (J : Set G) := hK.of_isClosed_subset J.isClosed hJK
  have hℓ (j : J) (v : SmoothFunctions P τ) : ℓ₀ (ρ (j : G) v) = ℓ₀ v := by
    have h := hJ₀ ⟨(j : G)⁻¹, J₀.toSubgroup.inv_mem ((show J ≤ J₀ from inf_le_left) j.property)⟩
    change ρ.dual ((j : G)⁻¹) ℓ.val = ℓ.val at h
    have h' := LinearMap.congr_fun h v
    change ℓ₀ (ρ ((j : G)⁻¹)⁻¹ v) = ℓ₀ v at h'
    rwa [inv_inv] at h'
  obtain ⟨S, d, hd⟩ := fixedDual_sum_evaluations hK hPK J hJ hP hLift
    (ℓ₀.comp (fixedVectors ρ J.toSubgroup).subtype)
  let R : OpenSubgroup K := ⟨J.toSubgroup.subgroupOf K.toSubgroup, J.isOpen.preimage continuous_subtype_val⟩
  let C (i : S) : Set K := (fun k : K => i.val⁻¹ * k) ⁻¹' (R : Set K)
  have hC (i : S) : IsClopen (C i) := ⟨R.isClosed.preimage (continuous_const.mul continuous_id),
    R.isOpen.preimage (continuous_const.mul continuous_id)⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : IsFiniteMeasure μK := ⟨isCompact_univ.measure_lt_top⟩
  have hmass (i : S) : (μK.real (C i) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (ENNReal.toReal_pos ((hC i).2.measure_ne_zero _ ⟨i.val, by simp [C, R]⟩)
      (measure_ne_top μK (C i))).ne'
  let Dᵢ (i : S) : LocallyConstant K (SmoothDual σ) :=
    ⟨(C i).indicator (fun _ => (μK.real (C i) : ℂ)⁻¹ • d i),
      (IsLocallyConstant.iff_eventually_eq _).2 fun k => by
        by_cases hk : k ∈ C i
        · filter_upwards [(hC i).2.mem_nhds hk] with k' hk'
          rw [Set.indicator_of_mem hk', Set.indicator_of_mem hk]
        · filter_upwards [(hC i).1.isOpen_compl.mem_nhds hk] with k' hk'
          rw [Set.indicator_of_notMem hk', Set.indicator_of_notMem hk]⟩
  let D := ∑ i : S, Dᵢ i
  have hDsum (k : K) : D k = ∑ i : S, Dᵢ i k :=
    _root_.map_sum (LocallyConstant.evalAddMonoidHom k) Dᵢ Finset.univ
  have hD (k : K) (j : J) : D (k * Subgroup.inclusion hJK j) = D k := by
    rw [hDsum, hDsum]
    apply Finset.sum_congr rfl
    intro i _
    have hj : Subgroup.inclusion hJK j ∈ R := j.property
    have heq : k * Subgroup.inclusion hJK j ∈ C i ↔ k ∈ C i := by
      change i.val⁻¹ * (k * Subgroup.inclusion hJK j) ∈ R ↔ i.val⁻¹ * k ∈ R
      rw [← mul_assoc]
      exact R.toSubgroup.mul_mem_cancel_right (show Subgroup.inclusion hJK j ∈ R.toSubgroup from hj)
    simp only [Dᵢ, LocallyConstant.coe_mk]
    by_cases hk : k ∈ C i
    · rw [Set.indicator_of_mem (heq.mpr hk), Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem (fun h => hk (heq.mp h)), Set.indicator_of_notMem hk]
  let kernel (v : SmoothFunctions P τ) (k : K) := smoothDualPairing σ (D k) (eval P τ v (k : G))
  have hint (v : SmoothFunctions P τ) : Integrable (kernel v) μK :=
    (D.isLocallyConstant.comp₂ ((eval_isLocallyConstant P τ v).comp_continuous continuous_subtype_val)
      (fun a b => smoothDualPairing σ a b)).continuous.integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  let A : Module.Dual ℂ (SmoothFunctions P τ) :=
    { toFun := fun v => ∫ k : K, kernel v k ∂μK
      map_add' v w := by
        change ∫ k : K, kernel (v + w) k ∂μK = _
        rw [show kernel (v + w) = fun k => kernel v k + kernel w k from
          funext fun k => (smoothDualPairing σ (D k)).map_add _ _, integral_add (hint v) (hint w)]
      map_smul' t v := by
        change ∫ k : K, kernel (t • v) k ∂μK = _
        rw [show kernel (t • v) = fun k => t • kernel v k from
          funext fun k => (smoothDualPairing σ (D k)).map_smul _ _, integral_smul]
        rfl }
  have hA (j : J) (v : SmoothFunctions P τ) : A (ρ (j : G) v) = A v := by
    change (∫ k : K, kernel (ρ (j : G) v) k ∂μK) = ∫ k : K, kernel v k ∂μK
    rw [← integral_mul_right_eq_self (μ := μK) (kernel v) (Subgroup.inclusion hJK j)]
    apply integral_congr_ae
    filter_upwards [] with k
    change smoothDualPairing σ (D k) (eval P τ v ((k : G) * (j : G))) =
      smoothDualPairing σ (D (k * Subgroup.inclusion hJK j)) (eval P τ v ((k : G) * (j : G)))
    rw [hD]
  have hfixed (v : fixedVectors ρ J.toSubgroup) : A v.1 = ℓ₀ v.1 := by
    have hv := hd v
    change ℓ₀ v.val = _ at hv
    rw [hv]
    change (∫ k : K, kernel v.1 k ∂μK) = _
    have hsum (k : K) : kernel v.1 k = ∑ i : S, (C i).indicator
        (fun _ => (μK.real (C i) : ℂ)⁻¹ * smoothDualPairing σ (d i) (eval P τ v.1 (i.val : G))) k := by
      simp only [kernel, hDsum, _root_.map_sum, LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hk : k ∈ C i
      · have hk' : (i.val⁻¹ * k : K).val ∈ J := hk
        have hg : (k : G) = (i.val : G) * (i.val⁻¹ * k : K).val := by simp
        simp only [Dᵢ, LocallyConstant.coe_mk, Set.indicator_of_mem hk, map_smul, LinearMap.smul_apply,
          smul_eq_mul]
        rw [hg, eval_mul_of_mem_fixedVectors P τ J.toSubgroup v.2 ⟨_, hk'⟩]
      · simp only [Dᵢ, LocallyConstant.coe_mk, Set.indicator_of_notMem hk, map_zero,
          LinearMap.zero_apply]
    simp_rw [hsum]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_indicator (hC i).2.measurableSet, setIntegral_const, Complex.real_smul,
        mul_inv_cancel_left₀ (hmass i)]
    · intro i _
      exact (integrable_const _).indicator (hC i).2.measurableSet
  refine ⟨D, D.isLocallyConstant, fun v => ?_⟩
  let vJ := fixedProjection μG ρ hρ J hJ v
  have h₁ : ℓ₀ vJ.1 = ℓ₀ v :=
    CompactCoefficientClass.apply_heckeAction_normalizedIndicator μG ρ hρ J hJ
      (fun j hj => hℓ ⟨j, hj⟩) v
  have h₂ : A vJ.1 = A v :=
    CompactCoefficientClass.apply_heckeAction_normalizedIndicator μG ρ hρ J hJ
      (fun j hj => hA ⟨j, hj⟩) v
  exact h₁.symm.trans ((hfixed vJ).symm.trans h₂)

end Langlands.GodementJacquet.SimpleAlgebra
