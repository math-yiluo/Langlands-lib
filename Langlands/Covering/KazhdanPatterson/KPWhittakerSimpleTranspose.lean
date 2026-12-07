import Langlands.Covering.KazhdanPatterson.KPWhittakerTranspose
import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleShellSum

/-! # The transpose of a convergent simple intertwiner -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open Geometric Induction Jacquet.Localization MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

local notation "T̃" => leviPreimage (BlockShape.singletons (r + 1)) σ

/-- The shell integral of a simple intertwiner: the integral of `ψ(t⁻¹) Φ(t)` over the shell
`ordShell k` of the `t` with `ord t = k`, where `Φ` is the shell function
`kpSimpleShellFunction`. -/
def kpSimpleShellIntegral (P : KPPrincipalSeriesCharacter σ D ε) (ψ : UnitaryAdditiveCharacter F)
    (i : Fin r) {g : σ.Extension} (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
    (μF : @Measure F (borel F)) (b : T̃) (v : P.torusRepresentation.obj.obj) (k : ℤ) : ℂ :=
  letI : MeasurableSpace F := borel F
  ∫ t in ordShell k, ψ.complex t⁻¹ * kpSimpleShellFunction hn P i hg b v t ∂μF

set_option maxHeartbeats 1000000 in
/-- The transpose of a convergent simple intertwiner, applied to the evaluation at a torus
coordinate `b`, is the rank-one cutoff integral `kpSimpleWhittakerCutoffIntegral` for every
sufficiently large compact open cutoff. -/
theorem kpWhittakerTranspose_simple_torusEvaluation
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
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (v : P.torusRepresentation.obj.obj),
      ∃ B : OpenSubgroup (kpWhittakerSubgroup σ D hn),
        IsCompact (B : Set (kpWhittakerSubgroup σ D hn)) ∧
        ∀ K' : OpenSubgroup (kpWhittakerSubgroup σ D hn), B ≤ K' →
          IsCompact (K' : Set (kpWhittakerSubgroup σ D hn)) →
          kpWhittakerTranspose hn ψ I μ ((P.weylTwist hg).torusEvaluation b) v =
            kpSimpleWhittakerCutoffIntegral hn P ψ i hg μF b
              (K' : Set (kpWhittakerSubgroup σ D hn)) v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ _ v
  let U := kpWhittakerSubgroup σ D hn
  let θ := kpWhittakerSmoothCharacter σ D hn ψ
  have hex := exists_kpSimpleWhittakerMatrix hn P ψ i hg μF hμF hnull I hI b μ
  let M := hex.choose
  have hM₁ : ∀ f : (P.principalSeries hn).obj,
      openOrbitJacquetFunctional
          (kpOpenCellLocalization σ D hn ε ψ (P.weylTwist hg).torusRepresentation)
          μ ((P.weylTwist hg).torusEvaluation b) (I f) =
        openOrbitJacquetFunctional (kpOpenCellLocalization σ D hn ε ψ P.torusRepresentation)
          μ M f :=
    hex.choose_spec.1
  have hT : kpWhittakerTranspose hn ψ I μ ((P.weylTwist hg).torusEvaluation b) = M :=
    kpWhittakerTranspose_eq_of_forall hn ψ I μ _ M (LinearMap.ext fun f => (hM₁ f).symm)
  have hK := kpWhittakerSubgroup_compactOpenBasis σ D hn
    (θ.toMonoidHom.ker : Set U) θ.isOpen_ker (one_mem _)
  have hB := hex.choose_spec.2 hK.choose hK.choose_spec.1 (fun k hk => hK.choose_spec.2 hk) v
  refine ⟨hB.choose, hB.choose_spec.1, fun K' hBK' hK' => ?_⟩
  rw [hT]
  exact hB.choose_spec.2 K' hBK' hK'

set_option maxHeartbeats 1000000 in
/-- **The transpose of a convergent simple intertwiner as a sum of shell integrals.** Under the
hypotheses of `kpSimpleWhittakerCutoffIntegral_eq_shellSum`, the transpose applied to the
evaluation at a torus coordinate `b` takes the value at `v` given by the shell integrals of the
shell function: the shell of order `1` plus `(1 - χ(π⁻¹))⁻¹` times the shells of orders
`0, -1, …, -(n - 1)`. -/
theorem kpWhittakerTranspose_simple_torusEvaluation_eq_shellSum
    (P : KPPrincipalSeriesCharacter σ D ε) (ψ : UnitaryAdditiveCharacter F)
    (i : Fin r) {g : σ.Extension}
    (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I) (b : T̃)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (hχπ : ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc π⁻¹ : ℂ)‖ < 1)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    letI : MeasurableSpace F := borel F
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (v : P.torusRepresentation.obj.obj),
      kpWhittakerTranspose hn ψ I μ ((P.weylTwist hg).torusEvaluation b) v =
        kpSimpleShellIntegral hn P ψ i hg μF b v 1 +
          (1 - (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc π⁻¹ :
            ℂ))⁻¹ *
            ∑ j : Fin n, kpSimpleShellIntegral hn P ψ i hg μF b v (-((j : ℕ) : ℤ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  let : MeasurableSpace F := borel F
  intro _ _ μ _ _ _ _ v
  let U := kpWhittakerSubgroup σ D hn
  have hB := kpWhittakerTranspose_simple_torusEvaluation hn P ψ i hg μF hμF hnull I hI b μ v
  let C : Set U := (hB.choose : Set U) ∪
    kpWhittakerSimpleRoot σ D hn i.rev '' (FML.lattice F (-1) : Set F)
  have hC : IsCompact C := hB.choose_spec.1.union
    ((isCompact_lattice (-1)).image (continuous_kpWhittakerSimpleRoot σ D hn i.rev))
  have hK := kpWhittakerSubgroup_compactContainment σ D hn C hC
  have hBK : hB.choose ≤ hK.choose := fun x hx => hK.choose_spec.2 (Or.inl hx)
  have hK'1 : ∀ a ∈ FML.lattice F (-1),
      kpWhittakerSimpleRoot σ D hn i.rev a ∈ hK.choose.toSubgroup :=
    fun a ha => hK.choose_spec.2 (Or.inr ⟨a, ha, rfl⟩)
  exact (hB.choose_spec.2 hK.choose hBK hK.choose_spec.1).trans
    (kpSimpleWhittakerCutoffIntegral_eq_shellSum hn P ψ i hg μF hμF H c hA hσ hn1 hχ1 hπ hχπ hψ0
      hy hψy b hK.choose.toSubgroup hK.choose_spec.1 hK'1 v)

end Langlands.KazhdanPatterson
