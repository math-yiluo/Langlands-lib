import Langlands.Covering.KazhdanPatterson.KPWhittakerRankOneCell
import Langlands.HarmonicAnalysis.AlgebraicIntegrand
import Langlands.HarmonicAnalysis.AlgebraicIntegral

/-! # Integration of the simple open-cell Gauss formula -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure
open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe u uX uY

section Cutoff

variable {U : Type u} [Group U] [MeasurableSpace U] [MeasurableMul U]

private theorem setIntegral_mul_left_of_support_subset (μ : Measure U) [IsMulLeftInvariant μ]
    (K : Subgroup U) (φ : U → ℂ) (hφ : Function.support φ ⊆ (K : Set U)) (a : U) :
    (∫ q in (K : Set U), φ (a * q) ∂μ) =
      (K : Set U).indicator (fun _ => ∫ q, φ q ∂μ) a := by
  by_cases ha : a ∈ K
  · rw [Set.indicator_of_mem ha, setIntegral_eq_integral_of_forall_compl_eq_zero,
      integral_mul_left_eq_self]
    intro q hq
    by_contra hn
    exact hq ((K.mul_mem_cancel_left ha).mp (hφ hn))
  · rw [Set.indicator_of_notMem ha]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro q hq
    by_contra hn
    exact ha ((K.mul_mem_cancel_right hq).mp (hφ hn))

end Cutoff

section FiniteIntegration

open HarmonicAnalysis

variable {X : Type uX} {Y : Type uY}
  [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- For a locally constant family of integrable scalar functions, integration over
a compact clopen parameter set interchanges with integration of the family members.
Only finitely many functions occur on the parameter set. -/
theorem setIntegral_integral_swap_of_locallyConstant
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasureOnCompacts ν]
    (K : Set Y) (hKo : IsClopen K) (hKc : IsCompact K) (f : Y → X → ℂ)
    (hf : IsLocallyConstant f) (hI : ∀ q ∈ K, Integrable (f q) μ) :
    (∫ q in K, (∫ t, f q t ∂μ) ∂ν) = ∫ t, (∫ q in K, f q t ∂ν) ∂μ := by
  let F := K.indicator f
  have hF : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_exists_open F).2
    intro q
    by_cases hq : q ∈ K
    · obtain ⟨O, hO, hqO, hconst⟩ := (IsLocallyConstant.iff_exists_open f).1 hf q
      refine ⟨O ∩ K, hO.inter hKo.2, ⟨hqO, hq⟩, fun y hy => ?_⟩
      simpa only [F, Set.indicator_of_mem hy.2, Set.indicator_of_mem hq] using hconst y hy.1
    · exact ⟨Kᶜ, hKo.1.isOpen_compl, hq, fun y hy => by
        rw [show F q = 0 from Set.indicator_of_notMem hq _,
          show F y = 0 from Set.indicator_of_notMem hy _]⟩
  have hFc : HasCompactSupport F :=
    hKc.of_isClosed_subset (isClosed_tsupport F) (closure_minimal (fun q hq => by
      by_contra hn
      exact hq (Set.indicator_of_notMem hn f)) hKo.1)
  let p := compactlySupportedSimpleFunc F hF hFc
  have hp := compactlySupportedSimpleFunc_finMeasSupp ν F hF hFc
  have hint (a : X → ℂ) (ha : a ∈ p.range) : Integrable a μ := by
    obtain ⟨q, rfl⟩ := SimpleFunc.mem_range.mp ha
    by_cases hq : q ∈ K
    · simpa only [p, compactlySupportedSimpleFunc_apply, F, Set.indicator_of_mem hq] using hI q hq
    · simp [p, F, Set.indicator_of_notMem hq]
  have hvalue (L : (X → ℂ) → ℂ) (hL : L 0 = 0) :
      (∫ q in K, L (f q) ∂ν) =
        ∑ a ∈ p.range, ((ν (p ⁻¹' {a})).toReal : ℂ) * L a := by
    calc
      _ = ∫ q, (p.map L) q ∂ν := by
        rw [← integral_indicator hKo.2.measurableSet]
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun q => ?_
        change K.indicator (fun q => L (f q)) q = L (F q)
        by_cases hq : q ∈ K
        · rw [Set.indicator_of_mem hq, show F q = f q from Set.indicator_of_mem hq _]
        · rw [Set.indicator_of_notMem hq, show F q = 0 from Set.indicator_of_notMem hq _, hL]
      _ = _ := by
        rw [← AlgebraicIntegral.integral_eq_bochner _ (hp.map hL),
          AlgebraicIntegral.integral_map _ hp L hL]
        rfl
  calc
    _ = ∑ a ∈ p.range, ((ν (p ⁻¹' {a})).toReal : ℂ) * (∫ t, a t ∂μ) :=
      hvalue (fun a => ∫ t, a t ∂μ) (by simp)
    _ = ∫ t, ∑ a ∈ p.range, ((ν (p ⁻¹' {a})).toReal : ℂ) * a t ∂μ := by
      rw [integral_finsetSum _ fun a ha => (hint a ha).const_mul _]
      simp only [integral_const_mul]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun t => (hvalue (· t) rfl).symm)

end FiniteIntegration

section RankOne

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε (BlockShape.singletons (r + 1)))

/-- The scalar integrand of the simple operator followed by open-cell
evaluation, weighted by the inverse Whittaker character. -/
def kpRankOneJacquetIntegrand (ψ : UnitaryAdditiveCharacter F) (i : Fin r)
    (g w : σ.Extension) (ℓ : τ.obj.obj →ₗ[ℂ] ℂ) :
    letI := D.topology
    Induction.SmoothFunctions (kpBorel σ) (kpBorelInducing σ D hn ε τ) →
      F → kpWhittakerSubgroup σ D hn → ℂ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro f t q
  exact (kpWhittakerCharacter σ D hn ψ q⁻¹ : ℂ) * ℓ
    (Induction.eval (kpBorel σ) (kpBorelInducing σ D hn ε τ) f
      (g⁻¹ * (kpWhittakerSimpleRoot σ D hn i t : σ.Extension) * (w⁻¹ * (q : σ.Extension))))

set_option maxHeartbeats 600000 in
theorem kpRankOneJacquetIntegrand_isLocallyConstant
    (ψ : UnitaryAdditiveCharacter F) (i : Fin r) (g w : σ.Extension)
    (ℓ : τ.obj.obj →ₗ[ℂ] ℂ) :
    letI := D.topology
    let ρ := kpBorelInducing σ D hn ε τ
    ∀ f : Induction.SmoothFunctions (kpBorel σ) ρ,
      IsLocallyConstant (fun q => fun t : F => kpRankOneJacquetIntegrand σ D hn ε τ ψ i g w ℓ f t q) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro ρ f
  let U := kpWhittakerSubgroup σ D hn
  let x (t : F) (q : U) :=
    g⁻¹ * (kpWhittakerSimpleRoot σ D hn i t : σ.Extension) * (w⁻¹ * (q : σ.Extension))
  have hfamily : IsLocallyConstant (fun q : U => fun t : F => Induction.eval (kpBorel σ) ρ f (x t q)) := by
    obtain ⟨L, hL⟩ := f.property
    let M := L.comap U.subtype continuous_subtype_val
    apply (IsLocallyConstant.iff_exists_open _).2
    intro q
    refine ⟨(q * ·) '' (M : Set U), isOpenMap_mul_left q _ M.isOpen, ⟨1, M.one_mem, mul_one q⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    funext t
    have hv := congrArg (fun y : Induction.EquivariantFunctions (kpBorel σ) ρ => y.val (x t q))
      (hL ⟨(k : σ.Extension), hk⟩)
    change Induction.eval (kpBorel σ) ρ f (x t q * (k : σ.Extension)) =
      Induction.eval (kpBorel σ) ρ f (x t q) at hv
    simpa only [x, Subgroup.coe_mul, mul_assoc] using hv
  have hθ : IsLocallyConstant (fun q : U => (kpWhittakerCharacter σ D hn ψ q⁻¹ : ℂ)) :=
    (isLocallyConstant_of_isOpen_ker (kpWhittakerCharacter σ D hn ψ)
      (isOpen_ker_kpWhittakerCharacter σ D hn ψ)).comp_continuous continuous_inv
  exact hθ.comp₂ hfamily (fun c h t => c * ℓ (h t))

set_option maxHeartbeats 600000 in
/-- Integrating the simple Gauss formula over a subgroup cutoff containing the
input restriction's support. When the reversed-root translation lies in the
cutoff, the integral is `ψ(t⁻¹)` times the full open-cell integral with the
Gauss diagonal acting on the inducing space; when it lies outside the cutoff,
the integral is zero. -/
theorem setIntegral_kpRankOneJacquetIntegrand
    (ψ : UnitaryAdditiveCharacter F) (i : Fin r) {g w : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
    (hw : projection σ w = permutation (r + 1) F Fin.revPerm) (t : Fˣ) :
    letI := D.topology
    let U := kpWhittakerSubgroup σ D hn
    let ρ := kpBorelInducing σ D hn ε τ
    let θ := kpWhittakerSmoothCharacter σ D hn ψ
    ∀ [MeasurableSpace U] [BorelSpace U] (μ : Measure U) [IsMulLeftInvariant μ]
        (K : OpenSubgroup U) (ℓ : τ.obj.obj →ₗ[ℂ] ℂ) (f : Induction.SmoothFunctions (kpBorel σ) ρ),
      Function.support (fun q : U => Induction.eval (kpBorel σ) ρ f (w⁻¹ * (q : σ.Extension))) ⊆
        (K : Set U) →
      (∫ q in (K : Set U), kpRankOneJacquetIntegrand σ D hn ε τ ψ i g w ℓ f (t : F) q ∂μ) =
        (K : Set U).indicator (fun _ => ψ.complex ((t : F)⁻¹) *
          ∫ q, jacquetCellIntegrand ρ θ w
            (ℓ.comp (ρ (kpSimpleWhittakerGaussFactor σ hn i g hg t))) f q ∂μ)
          (kpWhittakerSimpleRoot σ D hn i.rev ((t : F)⁻¹)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro U ρ θ _ _ μ _ K ℓ f hf
  let v := kpWhittakerSimpleRoot σ D hn i.rev ((t : F)⁻¹)
  let a := kpSimpleWhittakerGaussFactor σ hn i g hg t
  let φ := jacquetCellIntegrand ρ θ w (ℓ.comp (ρ a)) f
  have hφ : Function.support φ ⊆ (K : Set U) := by
    intro q hq
    apply hf
    intro hzero
    change Induction.eval (kpBorel σ) ρ f (w⁻¹ * (q : σ.Extension)) = 0 at hzero
    apply hq
    change (θ.toMonoidHom q⁻¹ : ℂ) * (ℓ.comp (ρ a)) (Induction.eval (kpBorel σ) ρ f
      (w⁻¹ * (q : σ.Extension))) = 0
    rw [hzero, map_zero, mul_zero]
  calc
    _ = ∫ q in (K : Set U), ψ.complex ((t : F)⁻¹) * φ (v * q) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun q =>
        kpJacquetIntegrand_simpleGauss_openCell σ D hn ε τ ψ i hg hw t ℓ f q)
    _ = ψ.complex ((t : F)⁻¹) * (K : Set U).indicator (fun _ => ∫ q, φ q ∂μ) v := by
      rw [integral_const_mul]
      exact congrArg (ψ.complex ((t : F)⁻¹) * ·)
        (setIntegral_mul_left_of_support_subset μ K.toSubgroup φ hφ v)
    _ = _ := by
      by_cases hv : v ∈ K
      · rw [Set.indicator_of_mem hv, Set.indicator_of_mem hv]
      · rw [Set.indicator_of_notMem hv, Set.indicator_of_notMem hv, mul_zero]

set_option maxHeartbeats 600000 in
open Classical in
/-- On a cutoff containing the test function's support, the iterated scalar
intertwining and Jacquet integral is the simple-root integral with an inverse
root cutoff. Absolute convergence is used for the inner operator integral. -/
theorem setIntegral_integral_kpRankOneJacquetIntegrand
    (ψ : UnitaryAdditiveCharacter F) (i : Fin r) {g w : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
    (hw : projection σ w = permutation (r + 1) F Fin.revPerm) :
    letI := D.topology
    let U := kpWhittakerSubgroup σ D hn
    let ρ := kpBorelInducing σ D hn ε τ
    let θ := kpWhittakerSmoothCharacter σ D hn ψ
    ∀ [MeasurableSpace U] [BorelSpace U] (μ : Measure U) [IsMulLeftInvariant μ]
        [IsFiniteMeasureOnCompacts μ] [MeasurableSpace F] (μF : Measure F) (_hμF : μF {0} = 0)
        (K : OpenSubgroup U) (_hK : IsCompact (K : Set U)) (ℓ : τ.obj.obj →ₗ[ℂ] ℂ)
        (f : Induction.SmoothFunctions (kpBorel σ) ρ),
      Function.support (fun q : U => Induction.eval (kpBorel σ) ρ f (w⁻¹ * (q : σ.Extension))) ⊆
        (K : Set U) →
      (∀ q ∈ K, Integrable (fun t => kpRankOneJacquetIntegrand σ D hn ε τ ψ i g w ℓ f t q) μF) →
      (∫ q in (K : Set U), (∫ t, kpRankOneJacquetIntegrand σ D hn ε τ ψ i g w ℓ f t q ∂μF) ∂μ) =
        ∫ t, if ht : t = 0 then 0 else
          (K : Set U).indicator (fun _ => ψ.complex t⁻¹ *
            ∫ q, jacquetCellIntegrand ρ θ w
              (ℓ.comp (ρ (kpSimpleWhittakerGaussFactor σ hn i g hg (Units.mk0 t ht)))) f q ∂μ)
            (kpWhittakerSimpleRoot σ D hn i.rev t⁻¹) ∂μF := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro U ρ θ _ _ μ _ _ _ μF hμF K hK ℓ f hsupp hI
  have hKo : IsClopen (K : Set U) := ⟨K.toSubgroup.isClosed_of_isOpen K.isOpen, K.isOpen⟩
  rw [setIntegral_integral_swap_of_locallyConstant μF μ (K : Set U) hKo hK _
    (kpRankOneJacquetIntegrand_isLocallyConstant σ D hn ε τ ψ i g w ℓ f) hI]
  apply integral_congr_ae
  have hne : ∀ᵐ t ∂μF, t ≠ (0 : F) := by
    rw [ae_iff]
    simpa using hμF
  filter_upwards [hne] with t ht
  simp only [dite_eq_right ht]
  exact setIntegral_kpRankOneJacquetIntegrand σ D hn ε τ ψ i hg hw (Units.mk0 t ht) μ K ℓ f hsupp

end RankOne

end Langlands.KazhdanPatterson
