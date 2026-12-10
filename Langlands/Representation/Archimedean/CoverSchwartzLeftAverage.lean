import Langlands.Representation.Archimedean.CoverSchwartzBasisBounds
import Mathlib.MeasureTheory.Integral.Prod

/-! # Compact weighted averages of Schwartz translates -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Function Langlands.Analysis Langlands.RealReductive MeasureTheory Filter Set

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)
  [MeasurableSpace E] [BorelSpace E] [MeasurableMul E] (μ : Measure E) [μ.IsMulLeftInvariant]

local notation "Dir" => R.lieAlgebra ⊕ R.lieAlgebra
local notation "A" => coverAlgebraicScale R p
local notation "Γ" => coverLeftRightOneParameter R p
local notation "S" => CoverSchwartzSpace R p μ
local notation "O" => coverSchwartzOrbitDerivative R p μ
local notation "L" => coverSchwartzDerivativeCLM R p μ
local notation "W" => coverWeightedDerivative R p
local notation "Tr" => coverSchwartzLeftTranslate R p hp μ

omit [IsTopologicalGroup E] [MeasurableSpace E] [BorelSpace E] [MeasurableMul E] in
include hp in
private theorem continuous_translatedBasisCoefficient {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.lieAlgebra) (i : Dir) (j : Fin d) :
    Continuous (fun a : E => coverOrbitBasisCoefficient R b (coverLeftTranslateDirection R p a i) j) := by
  cases i with
  | inl X =>
      let u (a : E) := R.toUnits (p a)
      have hu : Continuous u := R.isEmbedding.continuous.comp hp.isLocalHomeomorph.continuous
      have hAd : Continuous (fun a : E => R.adjoint (p a⁻¹) X) := by
        apply Topology.IsInducing.subtypeVal.continuous_iff.2
        change Continuous (fun a : E => ((R.adjoint (p a⁻¹) X : R.lieAlgebra) : 𝔸))
        simp_rw [R.coe_adjoint_apply, map_inv, inv_inv]
        exact ((Units.continuous_val.comp hu.inv).mul (continuous_const (y := (X : 𝔸)))).mul
          (Units.continuous_val.comp hu)
      exact (b.coord j).toContinuousLinearMap.continuous.comp hAd
  | inr X => exact continuous_const

include hp in
/-- The orbit derivative of a left translate is continuous jointly in the
translating element and the point of the orbit. -/
theorem continuous_coverSchwartzOrbitDerivative_leftTranslate (f : S) (w : List Dir) :
    Continuous (fun z : E × (E × E) => O (Tr z.1 f) w z.2) := by
  let b := Module.finBasis ℝ R.lieAlgebra
  have h (l v : List Dir) :
      Continuous (fun z : E × (E × E) =>
        O f (l ++ v.map (coverLeftTranslateDirection R p z.1)) z.2) := by
    induction v generalizing l with
    | nil =>
        simpa only [List.map_nil, List.append_nil, comp_def] using
          ((coverSchwartzOrbitDerivative_spec R p μ f).1 l).comp
            (continuous_snd : Continuous (Prod.snd : E × (E × E) → E × E))
    | cons i v ih =>
        have hSame (a : E) (j : Fin (Module.finrank ℝ R.lieAlgebra)) :
            coverOrbitBasisDirection R b (coverLeftTranslateDirection R p a i) j =
              coverOrbitBasisDirection R b i j := by cases i <;> rfl
        have hc (j : Fin (Module.finrank ℝ R.lieAlgebra)) :
            Continuous (fun z : E × (E × E) =>
              coverOrbitBasisCoefficient R b (coverLeftTranslateDirection R p z.1 i) j •
                O f ((l ++ [coverOrbitBasisDirection R b i j]) ++
                  v.map (coverLeftTranslateDirection R p z.1)) z.2) :=
          ((continuous_translatedBasisCoefficient R p hp b i j).comp continuous_fst).smul
            (ih (l ++ [coverOrbitBasisDirection R b i j]))
        refine (continuous_finsetSum Finset.univ fun j _ => hc j).congr (fun z => ?_)
        symm
        rw [List.map_cons, coverSchwartzOrbitDerivative_append_basis R b p hp μ f l]
        simp only [hSame, List.append_assoc, List.singleton_append]
  refine ((h [] w).comp
    (continuous_fst.prodMk ((continuous_snd.fst.mul continuous_fst).prodMk continuous_snd.snd))
      ).congr (fun z => ?_)
  exact (coverSchwartzOrbitDerivative_leftTranslate R p hp μ z.1 f w z.2).symm

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] (κ : Measure X) [IsFiniteMeasure κ] (j : C(X, E))

private def averagedOrbitDerivative (weight : C(X, ℂ)) (f : S) (w : List Dir) (z : E × E) : ℂ :=
  ∫ k, weight k * O (Tr (j k) f) w z ∂κ

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
private theorem continuous_averageIntegrand (weight : C(X, ℂ)) (f : S) (w : List Dir) :
    Continuous (fun x : X × (E × E) => weight x.1 * O (Tr (j x.1) f) w x.2) :=
  (weight.continuous.comp continuous_fst).mul
    ((continuous_coverSchwartzOrbitDerivative_leftTranslate R p hp μ f w).comp
      ((j.continuous.comp continuous_fst).prodMk continuous_snd))

omit [T2Space X] in
private theorem continuous_averagedOrbitDerivative (weight : C(X, ℂ)) (f : S) (w : List Dir) :
    Continuous (averagedOrbitDerivative R p hp μ κ j weight f w) := by
  let F : C((E × E) × X, ℂ) :=
    ⟨fun x => weight x.2 * O (Tr (j x.2) f) w x.1,
      (continuous_averageIntegrand R p hp μ j weight f w).comp (continuous_snd.prodMk continuous_fst)⟩
  refine ((compactWeightedIntegral κ (1 : C(X, ℂ))).continuous.comp
    (ContinuousMap.curry F).continuous).congr (fun z => ?_)
  rw [comp_apply, compactWeightedIntegral_apply]
  simp only [ContinuousMap.one_apply, smul_eq_mul, mul_one]
  rfl

private theorem hasDerivAt_averagedOrbitDerivative (weight : C(X, ℂ)) (f : S)
    (i : Dir) (w : List Dir) (z : E × E) :
    HasDerivAt (fun t : ℝ => averagedOrbitDerivative R p hp μ κ j weight f w
      (z * Γ i (Multiplicative.ofAdd t)))
      (averagedOrbitDerivative R p hp μ κ j weight f (i :: w) z) 0 := by
  let q (t : ℝ) := z * Γ i (Multiplicative.ofAdd t)
  have hq : Continuous q := continuous_const.mul (R.continuous_coverLeftRightOneParameter p hp i)
  have hc (v : List Dir) :
      Continuous (fun x : ℝ × X => weight x.2 * O (Tr (j x.2) f) v (q x.1)) :=
    (continuous_averageIntegrand R p hp μ j weight f v).comp
      (continuous_snd.prodMk (hq.comp continuous_fst))
  have hd k t := (R.hasDerivAt_coverOrbit_at p i
    (fun z' => (coverSchwartzOrbitDerivative_spec R p μ (Tr (j k) f)).2.1 i w z') z t).const_mul
      (weight k)
  have h := hasDerivAt_integral_of_compact_support κ isCompact_univ (hc w) (hc (i :: w))
    (fun _ _ _ hk => (hk (mem_univ _)).elim) (fun _ hk => (hk (mem_univ _)).elim)
    (fun t _ k => hd k t)
  change HasDerivAt (fun t => averagedOrbitDerivative R p hp μ κ j weight f w (q t))
    (averagedOrbitDerivative R p hp μ κ j weight f (i :: w) (q 0)) 0 at h
  have h₀ : q 0 = z := by
    change z * Γ i 1 = z
    rw [map_one, mul_one]
  rwa [h₀] at h

variable [SFinite μ] [SecondCountableTopology X] [SecondCountableTopology E]

omit [T2Space X] in
private theorem weightedAverage_integrable_and_le (weight : C(X, ℂ)) (f : S) (w : List Dir)
    (m : ℕ) {M : ℝ} (hM : ∀ k, ‖L w m (Tr (j k) f)‖ ≤ M) :
    let F := W m (averagedOrbitDerivative R p hp μ κ j weight f w)
    Integrable F μ ∧ ∫ g, ‖F g‖ ∂μ ≤ κ.real univ * (‖weight‖ * M) := by
  let T (k : X) := Tr (j k) f
  let h (x : X × E) := weight x.1 * W m (O (T x.1) w) x.2
  have hc : Continuous h := by
    have hScale : Continuous (fun g : E => (A g : ℂ) ^ m) :=
      (Complex.continuous_ofReal.comp (R.continuous_coverAlgebraicScale p hp)).pow m
    have hOrbit : Continuous (fun x : X × E => O (T x.1) w (1, x.2)) :=
      (continuous_coverSchwartzOrbitDerivative_leftTranslate R p hp μ f w).comp
        ((j.continuous.comp continuous_fst).prodMk (continuous_const.prodMk continuous_snd))
    exact (weight.continuous.comp continuous_fst).mul ((hScale.comp continuous_snd).mul hOrbit)
  have hS (k : X) : Integrable (fun g => h (k, g)) μ :=
    (memLp_one_iff_integrable.mp ((coverSchwartzOrbitDerivative_spec R p μ (T k)).2.2 w m)).const_mul
      (weight k)
  have hL (k : X) : (∫ g, ‖h (k, g)‖ ∂μ) ≤ ‖weight‖ * M := by
    have hae : (L w m (T k) : E → ℂ) =ᵐ[μ] W m (O (T k) w) :=
      MemLp.coeFn_toLp ((coverSchwartzOrbitDerivative_spec R p μ (T k)).2.2 w m)
    have hNorm : ‖L w m (T k)‖ = ∫ g, ‖W m (O (T k) w) g‖ ∂μ :=
      (L1.norm_eq_integral_norm _).trans (integral_congr_ae (hae.mono fun _ h => congrArg norm h))
    simp only [h, norm_mul, integral_const_mul, ← hNorm]
    exact mul_le_mul (ContinuousMap.norm_coe_le_norm _ _) (hM k) (norm_nonneg _) (norm_nonneg _)
  have hnon (k : X) : 0 ≤ ∫ g, ‖h (k, g)‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hprod : Integrable h (κ.prod μ) := by
    refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨Eventually.of_forall hS, ?_⟩
    exact (integrable_const (‖weight‖ * M)).mono'
      hc.aestronglyMeasurable.norm.integral_prod_right'
      (Eventually.of_forall fun k => by rw [Real.norm_of_nonneg (hnon k)]; exact hL k)
  have hEq : W m (averagedOrbitDerivative R p hp μ κ j weight f w) = fun g => ∫ k, h (k, g) ∂κ := by
    funext g
    change (A g : ℂ) ^ m * (∫ k, weight k * O (T k) w (1, g) ∂κ) = _
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun k => by
      change (A g : ℂ) ^ m * (weight k * O (T k) w (1, g)) =
        weight k * ((A g : ℂ) ^ m * O (T k) w (1, g))
      ring)
  dsimp only
  rw [hEq]
  refine ⟨hprod.integral_prod_right, ?_⟩
  calc
    _ ≤ ∫ g, ∫ k, ‖h (k, g)‖ ∂κ ∂μ :=
      integral_mono hprod.integral_prod_right.norm hprod.norm.integral_prod_right
        (fun _ => norm_integral_le_integral_norm _)
    _ = ∫ k, ∫ g, ‖h (k, g)‖ ∂μ ∂κ :=
      (integral_prod_symm _ hprod.norm).symm.trans (integral_prod _ hprod.norm)
    _ ≤ ∫ _ : X, ‖weight‖ * M ∂κ :=
      integral_mono hprod.norm.integral_prod_left (integrable_const _) hL
    _ = _ := by rw [integral_const, smul_eq_mul]

omit [IsTopologicalGroup E] [MeasurableSpace E] [BorelSpace E] [MeasurableMul E]
  [T2Space X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  [SecondCountableTopology E] in
include hp in
private theorem exists_coverAlgebraicScale_bound (j : C(X, E)) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ k, A (j k) ≤ T := by
  obtain ⟨C, hC⟩ := isCompact_univ.bddAbove_image
    ((R.continuous_coverAlgebraicScale p hp).comp j.continuous).continuousOn
  exact ⟨max 0 C, le_max_left _ _, fun k => (hC ⟨k, mem_univ _, rfl⟩).trans (le_max_right _ _)⟩

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] [SFinite μ] [SecondCountableTopology X]
  [SecondCountableTopology E] in
private theorem exists_coverSchwartzLeftTranslate_coordinate_bound (f : S)
    (w : List Dir) (m : ℕ) :
    ∃ M : ℝ, ∀ k, ‖L w m (Tr (j k) f)‖ ≤ M := by
  let b := Module.finBasis ℝ R.lieAlgebra
  obtain ⟨C, hC, hBounds⟩ := exists_coverSchwartzLeftTranslate_basis_bounds R b p hp μ w
  obtain ⟨T, _, hScale⟩ := exists_coverAlgebraicScale_bound R p hp j
  refine ⟨C * T ^ (2 * w.length + m) *
    ∑ v ∈ coverOrbitBasisWords R b w.length, ‖L v m f‖, fun k => ?_⟩
  exact ((hBounds (j k) f).2 m).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (zero_le_one.trans (one_le_coverAlgebraicScale R p (j k))) (hScale k) _) hC)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))

/-- Average the left translates of a Schwartz function against a continuous
scalar weight on a compact space. -/
def coverSchwartzLeftAverage (weight : C(X, ℂ)) (f : S) : S := by
  refine ⟨fun g => ∫ k, weight k * f.val ((j k)⁻¹ * g) ∂κ,
    averagedOrbitDerivative R p hp μ κ j weight f, ?_,
    continuous_averagedOrbitDerivative R p hp μ κ j weight f,
    hasDerivAt_averagedOrbitDerivative R p hp μ κ j weight f, ?_⟩
  · funext z
    rfl
  · intro w m
    obtain ⟨M, hM⟩ := exists_coverSchwartzLeftTranslate_coordinate_bound R p hp μ j f w m
    exact memLp_one_iff_integrable.mpr
      (weightedAverage_integrable_and_le R p hp μ κ j weight f w m hM).1

@[simp] theorem coverSchwartzLeftAverage_apply (weight : C(X, ℂ)) (f : S) (g : E) :
    (coverSchwartzLeftAverage R p hp μ κ j weight f).val g =
      ∫ k, weight k * f.val ((j k)⁻¹ * g) ∂κ := rfl

/-- Averaging commutes with the canonical orbit words. -/
theorem coverSchwartzOrbitDerivative_leftAverage (weight : C(X, ℂ)) (f : S)
    (w : List Dir) (z : E × E) :
    O (coverSchwartzLeftAverage R p hp μ κ j weight f) w z =
      ∫ k, weight k * O (Tr (j k) f) w z ∂κ :=
  congrFun (coverSchwartzOrbitDerivative_eq R p μ _
    (averagedOrbitDerivative R p hp μ κ j weight f) rfl
    (hasDerivAt_averagedOrbitDerivative R p hp μ κ j weight f) w) z

/-- A compact average inherits any uniform pointwise bound on a translated
orbit word, multiplied by the mass of the compact measure and the weight norm. -/
theorem norm_coverSchwartzOrbitDerivative_leftAverage_le (weight : C(X, ℂ)) (f : S)
    (w : List Dir) (z : E × E) {M : ℝ} (hM : ∀ k, ‖O (Tr (j k) f) w z‖ ≤ M) :
    ‖O (coverSchwartzLeftAverage R p hp μ κ j weight f) w z‖ ≤
      κ.real univ * (‖weight‖ * M) := by
  rw [coverSchwartzOrbitDerivative_leftAverage]
  rw [mul_comm (κ.real univ)]
  refine norm_integral_le_of_norm_le_const (μ := κ) (Eventually.of_forall fun k => ?_)
  rw [norm_mul]
  exact mul_le_mul (ContinuousMap.norm_coe_le_norm _ _) (hM k) (norm_nonneg _) (norm_nonneg _)

/-- The corresponding estimate for a weighted `L¹` coordinate uses a uniform
bound on that coordinate on the family of translates. -/
theorem norm_coverSchwartzDerivative_leftAverage_le (weight : C(X, ℂ)) (f : S)
    (w : List Dir) (m : ℕ) {M : ℝ} (hM : ∀ k, ‖L w m (Tr (j k) f)‖ ≤ M) :
    ‖L w m (coverSchwartzLeftAverage R p hp μ κ j weight f)‖ ≤
      κ.real univ * (‖weight‖ * M) := by
  let F := coverSchwartzLeftAverage R p hp μ κ j weight f
  have hae : (L w m F : E → ℂ) =ᵐ[μ] W m (O F w) :=
    MemLp.coeFn_toLp ((coverSchwartzOrbitDerivative_spec R p μ F).2.2 w m)
  change ‖L w m F‖ ≤ _
  rw [L1.norm_eq_integral_norm, integral_congr_ae (hae.mono fun _ h => congrArg norm h)]
  simp_rw [show O F w = averagedOrbitDerivative R p hp μ κ j weight f w from
    funext (coverSchwartzOrbitDerivative_leftAverage R p hp μ κ j weight f w)]
  exact (weightedAverage_integrable_and_le R p hp μ κ j weight f w m hM).2

/-- Averaging the translates of a fixed Schwartz function is continuous and
complex-linear in the scalar weight. -/
def coverSchwartzLeftAverageCLM (f : S) : C(X, ℂ) →L[ℂ] S := by
  let eval (g : E) : C(X, ℂ) →L[ℂ] ℂ :=
    compactWeightedIntegral κ
      ⟨fun k => O (Tr (j k) f) [] (1, g),
        (continuous_coverSchwartzOrbitDerivative_leftTranslate R p hp μ f []).comp
          (j.continuous.prodMk continuous_const)⟩
  have heval (weight : C(X, ℂ)) (g : E) :
      (coverSchwartzLeftAverage R p hp μ κ j weight f).val g = eval g weight := by
    simp [eval, coverSchwartzOrbitDerivative, iteratedRightDerivative, coverLeftRightOrbit,
      coverSchwartzLeftTranslate, smul_eq_mul]
  let avg : C(X, ℂ) →ₗ[ℂ] S :=
    { toFun := fun weight => coverSchwartzLeftAverage R p hp μ κ j weight f
      map_add' := fun u v => by
        apply Subtype.ext
        funext g
        change (coverSchwartzLeftAverage R p hp μ κ j (u + v) f).val g =
          (coverSchwartzLeftAverage R p hp μ κ j u f).val g +
          (coverSchwartzLeftAverage R p hp μ κ j v f).val g
        simp only [heval, map_add]
      map_smul' := fun c u => by
        apply Subtype.ext
        funext g
        change (coverSchwartzLeftAverage R p hp μ κ j (c • u) f).val g =
          c • (coverSchwartzLeftAverage R p hp μ κ j u f).val g
        simp only [heval, map_smul] }
  refine ⟨avg, (continuous_into_coverSchwartzSpace_iff R p μ _).2 fun w m => ?_⟩
  obtain ⟨M, hM⟩ := exists_coverSchwartzLeftTranslate_coordinate_bound R p hp μ j f w m
  let coord := (L w m).toLinearMap.comp avg
  have h (u : C(X, ℂ)) : ‖coord u‖ ≤ (κ.real univ * M) * ‖u‖ := by
    calc
      _ ≤ κ.real univ * (‖u‖ * M) :=
        norm_coverSchwartzDerivative_leftAverage_le R p hp μ κ j u f w m hM
      _ = _ := by ring
  exact (coord.mkContinuous (κ.real univ * M) h).continuous

@[simp] theorem coverSchwartzLeftAverageCLM_apply (f : S) (weight : C(X, ℂ)) :
    coverSchwartzLeftAverageCLM R p hp μ κ j f weight =
      coverSchwartzLeftAverage R p hp μ κ j weight f := rfl

end Langlands.Archimedean
