import Langlands.Global.GeneralLinearResidualBlockSwapFiberIntegrals
import Langlands.Global.AdelesSecondCountable

/-! # Fubini at one finite place for the adelic rectangular matrices

For a finite set `A` of finite places and a finite place `v ∉ A`, the integral of a function over
the adelic `(t + 1) × (r + 1)` matrices integral outside `A ∪ {v}` is the integral, over the
matrices integral outside `A`, of the integral over the local matrices at `v` of the translates by
`localMatrix v`. The local measure is `localBlockSwapMeasure r t v`, which gives the integral
local matrices volume one. The proof is an abstract Fubini statement for an additive map whose
fibres `{X | Y - ι X ∈ U}` have volume one over `W` and zero outside `W`. -/

noncomputable section

open MeasureTheory NumberField
open scoped ENNReal RestrictedProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairEisenstein (integralOutside)
open CuspidalPairEisenstein.OpenCellExhaustion

section Abstract

variable {G H : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableSub₂ G]
  [AddCommGroup H] [MeasurableSpace H]

/-- Fubini for the fibres of an additive map `ι : H →+ G`: if every fibre
`{X | Y - ι X ∈ U}` has `ν`-volume one for `Y ∈ W` and zero for `Y ∉ W`, then integrating
`f (ι X + Z)` over all `X` and then over `Z ∈ U` gives the integral of `f` over `W`, and the
function `(Z, X) ↦ 1_U(Z) f (ι X + Z)` is integrable for `μ.prod ν`. -/
theorem integral_setIntegral_add_hom (μ : Measure G) [μ.IsAddLeftInvariant] [SFinite μ]
    (ν : Measure H) [SFinite ν] (ι : H →+ G) (hι : Measurable ι)
    {U W : Set G} (hU : MeasurableSet U) (hW : MeasurableSet W)
    (hfib : ∀ Y, ν {X | Y - ι X ∈ U} = W.indicator 1 Y)
    {f : G → ℂ} (hfm : Measurable f) (hf : IntegrableOn f W μ) :
    Integrable (fun p : G × H => U.indicator (fun Z => f (ι p.2 + Z)) p.1) (μ.prod ν) ∧
      ∫ Z in U, (∫ X, f (ι X + Z) ∂ν) ∂μ = ∫ Y in W, f Y ∂μ := by
  classical
  -- the function on `H × G` after translating `Z` by `ι X`
  set P : Set (H × G) := (fun q : H × G => q.2 - ι q.1) ⁻¹' U with hP
  set K : H × G → ℂ := P.indicator (fun q => f q.2) with hK
  have hPm : MeasurableSet P := (measurable_snd.sub (hι.comp measurable_fst)) hU
  have hKm : Measurable K := (hfm.comp measurable_snd).indicator hPm
  set Φ : G × H → ℂ := fun p => U.indicator (fun Z => f (ι p.2 + Z)) p.1 with hΦ
  have hΦm : Measurable Φ :=
    (hfm.comp ((hι.comp measurable_snd).add measurable_fst)).indicator (measurable_fst hU)
  have hΦK (X : H) (Z : G) : Φ (Z, X) = K (X, ι X + Z) := by
    show U.indicator (fun Z => f (ι X + Z)) Z =
      ((fun q : H × G => q.2 - ι q.1) ⁻¹' U).indicator (fun q => f q.2) (X, ι X + Z)
    simp only [Set.indicator_apply, Set.mem_preimage, add_sub_cancel_left]
  have hfibm (Y : G) : MeasurableSet ((fun X => Y - ι X) ⁻¹' U) :=
    (measurable_const.sub hι) hU
  have hfibK (Y : G) :
      (fun X => K (X, Y)) = ((fun X => Y - ι X) ⁻¹' U).indicator (fun _ => f Y) := by
    funext X
    show ((fun q : H × G => q.2 - ι q.1) ⁻¹' U).indicator (fun q => f q.2) (X, Y) =
      ((fun X => Y - ι X) ⁻¹' U).indicator (fun _ => f Y) X
    simp only [Set.indicator_apply, Set.mem_preimage]
  have hfib' (Y : G) : ν ((fun X => Y - ι X) ⁻¹' U) = W.indicator 1 Y := hfib Y
  have hKfib (Y : G) : ∫⁻ X, ‖K (X, Y)‖ₑ ∂ν = W.indicator (fun Y => ‖f Y‖ₑ) Y := by
    have : (fun X => ‖K (X, Y)‖ₑ) =
        ((fun X => Y - ι X) ⁻¹' U).indicator (fun _ => ‖f Y‖ₑ) := by
      funext X
      show ‖((fun q : H × G => q.2 - ι q.1) ⁻¹' U).indicator (fun q => f q.2) (X, Y)‖ₑ =
        ((fun X => Y - ι X) ⁻¹' U).indicator (fun _ => ‖f Y‖ₑ) X
      simp only [Set.indicator_apply, Set.mem_preimage]
      split_ifs <;> simp
    rw [this, lintegral_indicator_const (hfibm Y), hfib']
    by_cases hY : Y ∈ W <;> simp [Set.indicator, hY]
  have hKint : ∫⁻ q, ‖K q‖ₑ ∂(ν.prod μ) = ∫⁻ Y in W, ‖f Y‖ₑ ∂μ := by
    rw [lintegral_prod_symm _ hKm.enorm.aemeasurable]
    simp_rw [hKfib]
    rw [lintegral_indicator hW]
  have hΦint : ∫⁻ p, ‖Φ p‖ₑ ∂(μ.prod ν) = ∫⁻ Y in W, ‖f Y‖ₑ ∂μ := by
    rw [lintegral_prod_symm _ hΦm.enorm.aemeasurable, ← hKint,
      lintegral_prod _ hKm.enorm.aemeasurable]
    refine lintegral_congr fun X => ?_
    simp_rw [hΦK]
    exact lintegral_add_left_eq_self (fun Y => ‖K (X, Y)‖ₑ) (ι X)
  have hΦI : Integrable Φ (μ.prod ν) :=
    ⟨hΦm.aestronglyMeasurable, by rw [HasFiniteIntegral, hΦint]; exact hf.2⟩
  have hKI : Integrable K (ν.prod μ) :=
    ⟨hKm.aestronglyMeasurable, by rw [HasFiniteIntegral, hKint]; exact hf.2⟩
  refine ⟨hΦI, ?_⟩
  calc ∫ Z in U, (∫ X, f (ι X + Z) ∂ν) ∂μ
      = ∫ Z, (∫ X, Φ (Z, X) ∂ν) ∂μ := by
        rw [← integral_indicator hU]
        refine integral_congr_ae (Filter.Eventually.of_forall fun Z => ?_)
        by_cases hZ : Z ∈ U <;> simp [hΦ, Set.indicator, hZ]
    _ = ∫ X, (∫ Z, Φ (Z, X) ∂μ) ∂ν := integral_integral_swap hΦI
    _ = ∫ X, (∫ Y, K (X, Y) ∂μ) ∂ν := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
        simp_rw [hΦK]
        exact integral_add_left_eq_self (fun Y => K (X, Y)) (ι X)
    _ = ∫ Y, (∫ X, K (X, Y) ∂ν) ∂μ := integral_integral_swap hKI
    _ = ∫ Y, W.indicator f Y ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
        dsimp only
        rw [hfibK Y, integral_indicator_const _ (hfibm Y), measureReal_def, hfib']
        by_cases hY : Y ∈ W <;> simp [Set.indicator, hY]
    _ = ∫ Y in W, f Y ∂μ := integral_indicator hW

end Abstract

section Place

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)
local notation "LocalMat" v:max =>
  Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
local notation "Integers" v:max =>
  Shahidi.integralMatrices (CompletionPadic.padicField v) (t + 1) (r + 1)

private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : SecondCountableTopology Mat :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → Adeles F))
private local instance : MeasurableSpace Mat := borel Mat
private local instance : BorelSpace Mat := ⟨rfl⟩
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v
private local instance (v : FinitePlace F) : LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)
private local instance (v : FinitePlace F) : SecondCountableTopology (LocalMat v) :=
  inferInstanceAs (SecondCountableTopology (Fin (t + 1) → Fin (r + 1) → FiniteCompletion F v))
private local instance (v : FinitePlace F) : LocallyCompactSpace (LocalMat v) :=
  inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → FiniteCompletion F v))
private local instance (v : FinitePlace F) : SigmaFinite (localBlockSwapMeasure r t v) := by
  unfold localBlockSwapMeasure
  infer_instance

/-- The adele with a single nonzero finite component depends continuously on that component. -/
theorem continuous_localAdele (v : FinitePlace F) : Continuous (localAdele (F := F) v) := by
  have hle : (Filter.cofinite : Filter (FinitePlace F)) ≤ Filter.principal ({v}ᶜ) :=
    Filter.le_principal_iff.2 (Set.finite_singleton v).compl_mem_cofinite
  let g : FiniteCompletion F v →
      Πʳ w : FinitePlace F, [FiniteCompletion F w, w.adicCompletionIntegers F]_[
        Filter.principal ({v}ᶜ)] :=
    fun x => ⟨fun w => finiteProjection F w (localAdele v x),
      Filter.eventually_principal.2 fun w hw => by
        beta_reduce
        rw [finiteProjection_localAdele_of_ne (Set.mem_compl_singleton_iff.1 hw)]
        exact zero_mem _⟩
  have hg : Continuous g := by
    refine RestrictedProduct.continuous_rng_of_principal.2 (continuous_pi fun w => ?_)
    by_cases hw : w = v
    · subst hw
      exact (continuous_id.congr fun x => (finiteProjection_localAdele _ x).symm)
    · exact (continuous_const.congr fun x => (finiteProjection_localAdele_of_ne hw x).symm)
  have hfin : Continuous fun x => (localAdele (F := F) v x).2 :=
    (RestrictedProduct.continuous_inclusion hle).comp hg
  have h : localAdele (F := F) v = fun x => ((0 : InfiniteAdeles F), (localAdele v x).2) :=
    funext fun _ => rfl
  rw [h]
  exact continuous_const.prodMk hfin

/-- The adelic matrix with a single nonzero finite component depends continuously on it. -/
theorem continuous_localMatrix {a b : ℕ} (v : FinitePlace F) :
    Continuous (localMatrix (F := F) (a := a) (b := b) v) :=
  continuous_matrix fun i j =>
    (continuous_localAdele v).comp ((continuous_apply j).comp (continuous_apply i))

variable (r t) in
/-- `localMatrix v` as an additive homomorphism. -/
def localMatrixHom (v : FinitePlace F) : LocalMat v →+ Mat :=
  AddMonoidHom.mk' (localMatrix v) (localMatrix_add v)

/-- The local matrices `X` with `Y - localMatrix v X` integral outside `A` form an integral
translate when `Y` is integral outside `A ∪ {v}`, and are empty otherwise. -/
theorem localBlockSwapMeasure_fiber (A : Finset (FinitePlace F)) (v : FinitePlace F)
    (hv : v ∉ A) (Y : Mat) :
    localBlockSwapMeasure r t v {X | Y - localMatrix v X ∈ integralOutside F r t A} =
      (integralOutside F r t (Finset.cons v A hv)).indicator 1 Y := by
  classical
  by_cases hY : Y ∈ integralOutside F r t (Finset.cons v A hv)
  · rw [Set.indicator_of_mem hY, Pi.one_apply]
    rw [mem_integralOutside_iff] at hY
    have hset : {X | Y - localMatrix v X ∈ integralOutside F r t A} =
        (fun X => -matrixComponent v Y + X) ⁻¹' (Integers v : Set (LocalMat v)) := by
      ext X
      change Y - localMatrix v X ∈ integralOutside F r t A ↔
        -matrixComponent v Y + X ∈ (Integers v : Set (LocalMat v))
      rw [SetLike.mem_coe, mem_integralMatrices_iff, mem_integralOutside_iff]
      constructor
      · intro h i j
        have hij := h v hv i j
        rw [matrixComponent_sub, matrixComponent_localMatrix] at hij
        rw [show (-matrixComponent v Y + X) i j = -((matrixComponent v Y - X) i j) by
          simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply]; abel]
        exact neg_mem hij
      · intro h w hw i j
        by_cases hwv : w = v
        · subst hwv
          rw [matrixComponent_sub, matrixComponent_localMatrix,
            show (matrixComponent w Y - X) i j = -((-matrixComponent w Y + X) i j) by
              simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply]; abel]
          exact neg_mem (h i j)
        · rw [matrixComponent_sub, matrixComponent_localMatrix_of_ne hwv, sub_zero]
          exact hY w (by simp [hwv, hw]) i j
    rw [hset, measure_preimage_add, localBlockSwapMeasure_integralMatrices]
  · rw [Set.indicator_of_notMem hY]
    have hempty : {X | Y - localMatrix v X ∈ integralOutside F r t A} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun X h => ?_
      change Y - localMatrix v X ∈ integralOutside F r t A at h
      apply hY
      rw [mem_integralOutside_iff] at h ⊢
      intro w hw i j
      rw [Finset.mem_cons, not_or] at hw
      have hij := h w hw.2 i j
      rwa [matrixComponent_sub, matrixComponent_localMatrix_of_ne hw.1, sub_zero] at hij
    rw [hempty, measure_empty]

/-- Fubini at one finite place: the integral over the matrices integral outside `A ∪ {v}` is
the integral over the matrices integral outside `A` of the local fibre integrals at `v`, and
the local fibres are integrable almost everywhere. -/
theorem setIntegral_integralOutside_cons_eq_setIntegral_localFiber
    (haar : Measure Mat) [haar.IsAddLeftInvariant] [SFinite haar]
    (A : Finset (FinitePlace F)) (v : FinitePlace F) (hv : v ∉ A)
    {f : Mat → ℂ} (hfm : Measurable f)
    (hf : IntegrableOn f (integralOutside F r t (Finset.cons v A hv)) haar) :
    (∀ᵐ Z ∂haar.restrict (integralOutside F r t A),
        Integrable (blockSwapLocalFiber v f Z) (localBlockSwapMeasure r t v)) ∧
      ∫ Y in integralOutside F r t (Finset.cons v A hv), f Y ∂haar =
        ∫ Z in integralOutside F r t A,
          (∫ X, blockSwapLocalFiber v f Z X ∂localBlockSwapMeasure r t v) ∂haar := by
  obtain ⟨hΦ, heq⟩ := integral_setIntegral_add_hom haar (localBlockSwapMeasure r t v)
    (localMatrixHom r t v) (continuous_localMatrix v).measurable
    (measurableSet_integralOutside A) (measurableSet_integralOutside _)
    (localBlockSwapMeasure_fiber A v hv) hfm hf
  refine ⟨?_, heq.symm⟩
  rw [ae_restrict_iff' (measurableSet_integralOutside A)]
  filter_upwards [hΦ.prod_right_ae] with Z hZ hZU
  refine hZ.congr (Filter.Eventually.of_forall fun X => ?_)
  simp only [Set.indicator_of_mem hZU]
  rfl

end Place

end Langlands.Global.GeneralLinearResidual
