import Langlands.Covering.KazhdanPatterson.KPWhittakerOpenCellFunctional
import Langlands.Covering.KazhdanPatterson.KPWhittakerTorusCoordinates

/-! # The simple intertwiner on Jacquet functionals of test vectors -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open NormalizedTwoCocycle.Extension (projection)
open Geometric Induction Jacquet.Localization MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction
attribute [local irreducible] kpOpenCellLocalization

universe u uG uV

section TestVector

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {P U : Subgroup G} {V : Type uV} [AddCommGroup V] [Module ℂ V]
variable [MeasurableSpace U] [OpensMeasurableSpace U]

omit [IsTopologicalGroup G] in
/-- The open-cell integral of a function restricting to `v` times the indicator of a compact
open subgroup on which `θ` is trivial. -/
theorem integral_jacquetCellIntegrand_of_eq_indicator (ρ : Representation ℂ P V)
    (θ : SmoothCharacter ℂ U) (w : G) (μ : Measure U) (K : OpenSubgroup U)
    (hθK : ∀ k ∈ K, θ.toMonoidHom k = 1) (v : V) (f : SmoothFunctions P ρ)
    (hf : ∀ q : U, eval P ρ f (w⁻¹ * (q : G)) = (K : Set U).indicator (fun _ => v) q)
    (ℓ : V →ₗ[ℂ] ℂ) :
    ∫ q, jacquetCellIntegrand ρ θ w ℓ f q ∂μ = (μ (K : Set U)).toReal * ℓ v := by
  have h : jacquetCellIntegrand ρ θ w ℓ f = (K : Set U).indicator (fun _ => ℓ v) := by
    funext q
    rw [jacquetCellIntegrand, hf q]
    by_cases hq : q ∈ K
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq,
        hθK _ (K.toSubgroup.inv_mem hq), Units.val_one, one_mul]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, map_zero, mul_zero]
  rw [h, integral_indicator K.isOpen.measurableSet, setIntegral_const, Complex.real_smul,
    measureReal_def]

end TestVector

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

local notation "T̃" => leviPreimage (BlockShape.singletons (r + 1)) σ

open Classical in
/-- The rank-one cutoff integral giving the matrix entry of a simple intertwiner on Jacquet
functionals: the integral over `t ≠ 0` of `ψ(t⁻¹) ev_{b'}(ρ(γ_t) v)`, where `γ_t` is the
covered diagonal element `kpSimpleWhittakerGaussFactor` and `b'` the permuted torus
coordinate, cut off to those `t` whose reversed root element `u(t⁻¹)` lies in `K'`. -/
def kpSimpleWhittakerCutoffIntegral (P : KPPrincipalSeriesCharacter σ D ε)
    (ψ : UnitaryAdditiveCharacter F) (i : Fin r) {g : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
    (μF : @Measure F (borel F)) (b : T̃) (K' : Set (kpWhittakerSubgroup σ D hn))
    (v : P.torusRepresentation.obj.obj) : ℂ :=
  letI : MeasurableSpace F := borel F
  ∫ t, if ht : t = 0 then 0 else
    K'.indicator (fun _ => ψ.complex t⁻¹ *
      ((P.torusEvaluation (torusPermutationConj σ hg b)).comp
        (kpBorelInducing σ D hn ε P.torusRepresentation
          (kpSimpleWhittakerGaussFactor σ hn i g hg (Units.mk0 t ht)))) v)
      (kpWhittakerSimpleRoot σ D hn i.rev t⁻¹) ∂μF

set_option maxHeartbeats 4000000 in
open Classical in
/-- The Jacquet functional at a torus coordinate of the output of a convergent simple
intertwiner, evaluated on a test vector of the source. The test vector restricts on the open
cell to `v` times the indicator of `K`; the value is `μ(K)` times a single rank-one integral,
for every compact open cutoff containing a fixed one. -/
theorem openOrbitJacquetFunctional_simpleIntertwining_testVector
    (P : KPPrincipalSeriesCharacter σ D ε) (ψ : UnitaryAdditiveCharacter F)
    (i : Fin r) {g : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I) (b : T̃) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    letI : MeasurableSpace F := borel F
    let U := kpWhittakerSubgroup σ D hn
    let θ := kpWhittakerSmoothCharacter σ D hn ψ
    let Q := P.weylTwist hg
    let eP := kpOpenCellLocalization σ D hn ε ψ P.torusRepresentation
    let eQ := kpOpenCellLocalization σ D hn ε ψ Q.torusRepresentation
    ∀ [MeasurableSpace U] [BorelSpace U] (μ : Measure U) [IsMulLeftInvariant μ]
      [IsMulRightInvariant μ] [IsFiniteMeasureOnCompacts μ]
      (K : OpenSubgroup U), IsCompact (K : Set U) → (∀ k ∈ K, θ.toMonoidHom k = 1) →
      ∀ v : P.torusRepresentation.obj.obj,
      ∃ f : (P.principalSeries hn).obj,
        (∀ ℓ, openOrbitJacquetFunctional eP μ ℓ f = (μ (K : Set U)).toReal * ℓ v) ∧
        ∃ B : OpenSubgroup U, IsCompact (B : Set U) ∧
          ∀ K' : OpenSubgroup U, B ≤ K' → IsCompact (K' : Set U) →
            openOrbitJacquetFunctional eQ μ (Q.torusEvaluation b) (I f) =
              (μ (K : Set U)).toReal *
                kpSimpleWhittakerCutoffIntegral hn P ψ i hg μF b (K' : Set U) v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  let : MeasurableSpace F := borel F
  intro U θ Q eP eQ _ _ μ _ _ _ K hK hθK v
  let ρP := kpBorelInducing σ D hn ε P.torusRepresentation
  obtain ⟨f, hf, hval⟩ := exists_openOrbitJacquetFunctional_eq_measure_mul eP μ K hK hθK v
  refine ⟨f, hval, ?_⟩
  have hlim : IsLimitOfCompactSubgroups U := fun C hC => by
    obtain ⟨L, hL, hCL⟩ := kpWhittakerSubgroup_compactContainment σ D hn C hC
    exact ⟨L.toSubgroup, hL, hCL⟩
  obtain ⟨B₀, hB₀, hstab⟩ :=
    truncatedJacquetIntegral_eventually_eq_openOrbitJacquetFunctional eQ hlim K hK μ (I f)
  obtain ⟨B, hB, hBsub⟩ := kpWhittakerSubgroup_compactContainment σ D hn
    ((B₀ : Set U) ∪ (K : Set U)) (hB₀.union hK)
  refine ⟨B, hB, fun K' hBK' hK' => ?_⟩
  have hB₀K' : B₀ ≤ K' := fun q hq => hBK' (hBsub (Or.inl hq))
  have hKK' : (K : Set U) ⊆ K' := fun q hq => hBK' (hBsub (Or.inr hq))
  have hsupp : Function.support
      (fun q : U =>
        Induction.eval (kpBorel σ) ρP f ((kpOpenCellRepresentative σ)⁻¹ * (q : σ.Extension))) ⊆
        (K' : Set U) := by
    intro q hq
    apply hKK'
    by_contra hqK
    exact hq ((hf q).trans (Set.indicator_of_notMem hqK _))
  rw [← hstab K' hB₀K' hK' (Q.torusEvaluation b),
    kpTruncatedJacquetIntegral_simpleIntertwining hn P ψ i hg
      (projection_kpOpenCellRepresentative σ) μF hμF hnull I hI b μ K' hK' f hsupp,
    kpSimpleWhittakerCutoffIntegral, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  split_ifs with ht
  · rw [mul_zero]
  · by_cases hmem : kpWhittakerSimpleRoot σ D hn i.rev t⁻¹ ∈ (K' : Set U)
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
        integral_jacquetCellIntegrand_of_eq_indicator ρP θ (kpOpenCellRepresentative σ) μ K hθK v
          f hf]
      exact mul_left_comm _ _ _
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]

set_option maxHeartbeats 1000000 in
open Classical in
/-- The matrix row of a convergent simple intertwiner on Jacquet functionals. For finite
dimensional inducing data, the Jacquet functional at the torus coordinate `b` of the output,
composed with the intertwiner, is the Jacquet functional of a linear form `M` on the source
inducing space. Its value at `v` is the rank-one integral of
`ψ(t⁻¹) ev_{b'}(ρ(γ_t) v)` over every sufficiently large compact open cutoff. -/
theorem exists_kpSimpleWhittakerMatrix
    (P : KPPrincipalSeriesCharacter σ D ε) (ψ : UnitaryAdditiveCharacter F)
    (i : Fin r) {g : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I) (b : T̃)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj] :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    letI : MeasurableSpace F := borel F
    let U := kpWhittakerSubgroup σ D hn
    let θ := kpWhittakerSmoothCharacter σ D hn ψ
    let Q := P.weylTwist hg
    let eP := kpOpenCellLocalization σ D hn ε ψ P.torusRepresentation
    let eQ := kpOpenCellLocalization σ D hn ε ψ Q.torusRepresentation
    ∀ [MeasurableSpace U] [BorelSpace U] (μ : Measure U) [IsMulLeftInvariant μ]
      [IsMulRightInvariant μ] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure],
      ∃ M : P.torusRepresentation.obj.obj →ₗ[ℂ] ℂ,
        (∀ f : (P.principalSeries hn).obj,
          openOrbitJacquetFunctional eQ μ (Q.torusEvaluation b) (I f) =
            openOrbitJacquetFunctional eP μ M f) ∧
        ∀ (K : OpenSubgroup U), IsCompact (K : Set U) → (∀ k ∈ K, θ.toMonoidHom k = 1) →
        ∀ v : P.torusRepresentation.obj.obj, ∃ B : OpenSubgroup U, IsCompact (B : Set U) ∧
          ∀ K' : OpenSubgroup U, B ≤ K' → IsCompact (K' : Set U) →
            M v = kpSimpleWhittakerCutoffIntegral hn P ψ i hg μF b (K' : Set U) v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  let : MeasurableSpace F := borel F
  intro U θ Q eP eQ _ _ μ _ _ _ _
  let ρP := kpBorelInducing σ D hn ε P.torusRepresentation
  let Λ : Module.Dual ℂ (SmoothFunctions (kpBorel σ) ρP) :=
    (openOrbitJacquetFunctional eQ μ (Q.torusEvaluation b)).comp I.toLinearMap
  have hΛ : Λ ∈ kpWhittakerFunctionals σ D hn ψ (Induction.smoothInduced (kpBorel σ) ρP) := by
    rw [mem_kpWhittakerFunctionals]
    intro x f
    exact (congrArg (openOrbitJacquetFunctional eQ μ (Q.torusEvaluation b))
      (Representation.IntertwiningMap.isIntertwining _ _
        (show (P.principalSeries hn).obj.representation.IntertwiningMap
          (Q.principalSeries hn).obj.representation from I) x.val f)).trans
        (openOrbitJacquetFunctional_translate eQ μ (Q.torusEvaluation b) x (I f))
  obtain ⟨M, hM⟩ :=
    exists_openOrbitJacquetFunctional_eq σ D hn ε ψ P.torusRepresentation μ Λ hΛ
  refine ⟨M, fun f => (LinearMap.congr_fun hM f).symm, fun K hK hθK v => ?_⟩
  obtain ⟨f, hval, B, hB, hint⟩ :=
    openOrbitJacquetFunctional_simpleIntertwining_testVector hn P ψ i hg μF hμF hnull I hI b μ
      K hK hθK v
  refine ⟨B, hB, fun K' hBK' hK' => ?_⟩
  have h₁ : openOrbitJacquetFunctional eQ μ (Q.torusEvaluation b) (I f) =
      (μ (K : Set U)).toReal * M v :=
    (LinearMap.congr_fun hM f).symm.trans (hval M)
  have hpos : (μ (K : Set U)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.mpr ⟨K.isOpen.measure_ne_zero μ ⟨1, K.one_mem⟩, hK.measure_ne_top⟩
  exact mul_left_cancel₀ (by exact_mod_cast hpos) (h₁.symm.trans (hint K' hBK' hK'))

end Langlands.KazhdanPatterson
