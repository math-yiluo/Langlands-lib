import Langlands.Covering.KazhdanPatterson.KPWhittakerDimensionProof
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # The stable Jacquet integral on a single surviving free orbit -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Geometric Induction Jacquet.Localization MeasureTheory MeasureTheory.Measure

universe uG uV

section Truncation

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {P U : Subgroup G} {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ P V) (θ : SmoothCharacter ℂ U) (w : G)

/-- Inverse-character weighting of the evaluation at `w⁻¹ q`. -/
def jacquetCellIntegrand (ℓ : V →ₗ[ℂ] ℂ) (f : SmoothFunctions P ρ) (q : U) : ℂ :=
  (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (eval P ρ f (w⁻¹ * (q : G)))

theorem jacquetCellIntegrand_isLocallyConstant (ℓ : V →ₗ[ℂ] ℂ) (f : SmoothFunctions P ρ) :
    IsLocallyConstant (jacquetCellIntegrand ρ θ w ℓ f) :=
  ((isLocallyConstant_of_isOpen_ker θ.toMonoidHom θ.isOpen_ker).comp_continuous continuous_inv).mul
    (((eval_isLocallyConstant P ρ f).comp ℓ).comp_continuous
      (continuous_const.mul continuous_subtype_val))

variable [T2Space G] [MeasurableSpace U] [BorelSpace U]

/-- The scalar Jacquet integral truncated to a compact open subgroup. -/
def truncatedJacquetIntegral (μ : Measure U) [IsFiniteMeasureOnCompacts μ]
    (K : OpenSubgroup U) (hK : IsCompact (K : Set U)) (ℓ : V →ₗ[ℂ] ℂ) :
    SmoothFunctions P ρ →ₗ[ℂ] ℂ where
  toFun f := ∫ q in (K : Set U), jacquetCellIntegrand ρ θ w ℓ f q ∂μ
  map_add' f g := by
    have heq : jacquetCellIntegrand ρ θ w ℓ (f + g) =
        jacquetCellIntegrand ρ θ w ℓ f + jacquetCellIntegrand ρ θ w ℓ g := by
      funext q
      change (θ.toMonoidHom q⁻¹ : ℂ) * ℓ
        (eval P ρ f (w⁻¹ * (q : G)) + eval P ρ g (w⁻¹ * (q : G))) = _
      simp [jacquetCellIntegrand, mul_add]
    rw [heq]
    apply integral_add
    · exact (jacquetCellIntegrand_isLocallyConstant ρ θ w ℓ f).continuous.continuousOn
        |>.integrableOn_compact hK
    · exact (jacquetCellIntegrand_isLocallyConstant ρ θ w ℓ g).continuous.continuousOn
        |>.integrableOn_compact hK
  map_smul' c f := by
    have heq : jacquetCellIntegrand ρ θ w ℓ (c • f) =
        c • jacquetCellIntegrand ρ θ w ℓ f := by
      funext q
      change (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (c • eval P ρ f (w⁻¹ * (q : G))) = _
      simp [jacquetCellIntegrand, smul_eq_mul, mul_left_comm]
    rw [heq]
    exact integral_smul c _

theorem truncatedJacquetIntegral_translate (μ : Measure U) [IsFiniteMeasureOnCompacts μ]
    [IsMulRightInvariant μ] (K : OpenSubgroup U) (hK : IsCompact (K : Set U))
    (ℓ : V →ₗ[ℂ] ℂ) (f : SmoothFunctions P ρ) (k : K) :
    truncatedJacquetIntegral ρ θ w μ K hK ℓ ((smoothInduced P ρ) (k.val : G) f) =
      (θ.toMonoidHom k.val : ℂ) * truncatedJacquetIntegral ρ θ w μ K hK ℓ f := by
  let a := jacquetCellIntegrand ρ θ w ℓ f
  let b := jacquetCellIntegrand ρ θ w ℓ ((smoothInduced P ρ) (k.val : G) f)
  let χ : ℂ := θ.toMonoidHom k.val
  change (∫ q in (K : Set U), b q ∂μ) = χ * ∫ q in (K : Set U), a q ∂μ
  rw [← integral_indicator K.isOpen.measurableSet, ← integral_indicator K.isOpen.measurableSet]
  have hcov (q : U) : b q = χ * a (q * k.val) := by
    have harg : w⁻¹ * ((q * k.val : U) : G) = (w⁻¹ * (q : G)) * (k.val : G) :=
      (mul_assoc _ _ _).symm
    change (θ.toMonoidHom q⁻¹ : ℂ) * ℓ
      (eval P ρ f ((w⁻¹ * (q : G)) * (k.val : G))) =
        (θ.toMonoidHom k.val : ℂ) * ((θ.toMonoidHom (q * k.val)⁻¹ : ℂ) *
          ℓ (eval P ρ f (w⁻¹ * ((q * k.val : U) : G))))
    rw [harg, mul_inv_rev, map_mul, Units.val_mul, ← mul_assoc, ← mul_assoc,
      ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, one_mul]
  have htranslate : (K : Set U).indicator b =
      fun q => χ * ((K : Set U).indicator a) (q * k.val) := by
    funext q
    have hmem : q * k.val ∈ K ↔ q ∈ K := K.toSubgroup.mul_mem_cancel_right k.property
    by_cases hq : q ∈ K
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (hmem.mpr hq), hcov]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (fun h => hq (hmem.mp h)),
        mul_zero]
  rw [htranslate, integral_const_mul, integral_mul_right_eq_self]

private theorem truncatedJacquetIntegral_eq_zero_of_mem_relations
    (μ : Measure U) [IsFiniteMeasureOnCompacts μ] [IsMulRightInvariant μ]
    (K : OpenSubgroup U) (hK : IsCompact (K : Set U)) (ℓ : V →ₗ[ℂ] ℂ)
    {L : Subgroup U} (hLK : L ≤ K.toSubgroup) (f : SmoothFunctions P ρ)
    (hf : f ∈ relations ((smoothInduced P ρ).comp U.subtype) L (θ.toMonoidHom.comp L.subtype)) :
    truncatedJacquetIntegral ρ θ w μ K hK ℓ f = 0 := by
  apply (show relations ((smoothInduced P ρ).comp U.subtype) L (θ.toMonoidHom.comp L.subtype) ≤
      LinearMap.ker (truncatedJacquetIntegral ρ θ w μ K hK ℓ) from ?_) hf
  apply Submodule.span_le.2
  rintro _ ⟨⟨k, v⟩, rfl⟩
  change truncatedJacquetIntegral ρ θ w μ K hK ℓ
    ((smoothInduced P ρ) (k.val : G) v - (θ.toMonoidHom k.val : ℂ) • v) = 0
  rw [map_sub, map_smul, truncatedJacquetIntegral_translate ρ θ w μ K hK ℓ v
    (⟨k.val, hLK k.property⟩ : K), smul_eq_mul, sub_self]

end Truncation

section Stabilization

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G]
variable {P U : Subgroup G} {V : Type uV} [AddCommGroup V] [Module ℂ V]
private theorem compactSupport_of_trivialStabilizer (H : Subgroup U) [Subsingleton H]
    (τ : Representation ℂ H V) (g : CompactFunctions H τ) :
    HasCompactSupport (eval H τ g.val) := by
  have hH : H = ⊥ := le_antisymm (fun q hq => Subgroup.mem_bot.mpr
    (congrArg Subtype.val (Subsingleton.elim (⟨q, hq⟩ : H) 1))) bot_le
  subst H
  have hc := g.property.image QuotientIntegration.trivialQuotientHomeomorph.continuous
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hc.isClosed
  intro q hq
  exact ⟨quotientMap ⊥ q, ⟨q, hq, rfl⟩, QuotientIntegration.trivialQuotientHomeomorph_mk q⟩

variable [MeasurableSpace U] [BorelSpace U]

/-- The open-orbit Jacquet integrals of a smooth vector stabilize to the ordinary
Fourier integral of a compact representative of its localized orbit class. The same
cutoff works for every linear form on the inducing space. -/
theorem truncatedJacquetIntegral_stabilizes
    (ρ : Representation ℂ P V) (θ : SmoothCharacter ℂ U) (w : G)
    (e : SmoothInducedOrbitLocalization P U w ρ θ.toMonoidHom)
    [Subsingleton (orbitStabilizer P U w)]
    (hlim : IsLimitOfCompactSubgroups U)
    (K₀ : OpenSubgroup U) (hK₀ : IsCompact (K₀ : Set U))
    (μ : Measure U) [IsFiniteMeasureOnCompacts μ] [IsMulRightInvariant μ]
    (f : SmoothFunctions P ρ)
    (g : CompactFunctions (orbitStabilizer P U w) (ρ.comp (stabilizerToInducing P U w)))
    (hg : e.equiv (mk _ U θ.toMonoidHom f) = mk _ (⊤ : Subgroup U)
      (θ.toMonoidHom.comp (⊤ : Subgroup U).subtype) g) :
    ∃ B : OpenSubgroup U, IsCompact (B : Set U) ∧
      ∀ (K : OpenSubgroup U), B ≤ K → ∀ (hK : IsCompact (K : Set U)) (ℓ : V →ₗ[ℂ] ℂ),
        truncatedJacquetIntegral ρ θ w μ K hK ℓ f =
          ∫ q, (θ.toMonoidHom q⁻¹ : ℂ) * ℓ (eval _ _ g.val q) ∂μ := by
  obtain ⟨f₀, hf₀, heval⟩ := e.lift_compact g
  have hmk := e.equiv.injective (hg.trans hf₀.symm)
  have hrel : f - f₀ ∈ relations (smoothInduced P ρ) U θ.toMonoidHom :=
    (mk_eq_zero (smoothInduced P ρ) U θ.toMonoidHom (f - f₀)).mp (by
      rw [map_sub, hmk, sub_self])
  obtain ⟨L, hL, hdiff⟩ :=
    (mem_relations_iff_compact U hlim θ.toMonoidHom (smoothInduced P ρ) (f - f₀)).mp hrel
  have hgc := compactSupport_of_trivialStabilizer _ _ g
  obtain ⟨D, hD, hcontain⟩ :=
    hlim ((K₀ : Set U) ∪ (L : Set U) ∪ tsupport (eval _ _ g.val)) ((hK₀.union hL).union hgc)
  let B : OpenSubgroup U :=
    ⟨D, Subgroup.isOpen_mono (show K₀.toSubgroup ≤ D from fun q hq =>
      hcontain (Or.inl (Or.inl hq))) K₀.isOpen⟩
  refine ⟨B, hD, fun K hBK hK ℓ => ?_⟩
  have hLK : L ≤ K.toSubgroup := fun q hq => hBK (hcontain (Or.inl (Or.inr hq)))
  have hz :=
    truncatedJacquetIntegral_eq_zero_of_mem_relations ρ θ w μ K hK ℓ hLK (f - f₀) hdiff
  rw [map_sub, sub_eq_zero] at hz
  rw [hz]
  change (∫ q in (K : Set U), jacquetCellIntegrand ρ θ w ℓ f₀ q ∂μ) = _
  simp_rw [jacquetCellIntegrand, ← heval]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  have hq' : q ∉ tsupport (eval _ _ g.val) :=
    fun h => hq (hBK (hcontain (Or.inr h)))
  rw [image_eq_zero_of_notMem_tsupport hq', map_zero, mul_zero]

end Stabilization

end Langlands.KazhdanPatterson
