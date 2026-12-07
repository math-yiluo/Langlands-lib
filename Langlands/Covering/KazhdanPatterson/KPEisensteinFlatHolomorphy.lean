import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatBorelExpansion
import Langlands.Analysis.SeveralComplex.ParametricIntegral

/-!
# Holomorphy of the Kazhdan–Patterson Eisenstein series of a flat family in the range of convergence

For a flat family `F` through a section `f ∈ 𝓕₀(ω)` with real exponent `l`, the Eisenstein series
`ν ↦ E(g, F ν)` and the intertwining integrals `ν ↦ I_w (F ν) (g)` are holomorphic on the open set
`kpEisensteinConvergenceSet l` of parameters `ν` for which `l + Re ν` is dominant.
-/
noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Metric Langlands.Global Langlands.GeneralLinear NumberField Topology
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.SeveralComplex
open Langlands.Global.PrimitiveAdelicHeight
open scoped NNReal

universe u v w

namespace Langlands.Analysis.SeveralComplex

/-- A series of entire functions on `ℂᵐ` with summable bounds on a ball around every point of `W`
is complex differentiable on `W`. -/
theorem differentiableOn_tsum_of_locally_summable_bound {ι : Type*} {m : ℕ}
    (f : ι → (Fin m → ℂ) → ℂ) {W : Set (Fin m → ℂ)} (hf : ∀ i, Differentiable ℂ (f i))
    (hbd : ∀ s₀ ∈ W, ∃ ε > 0, ∃ u : ι → ℝ, Summable u ∧ ∀ s ∈ ball s₀ ε, ∀ i, ‖f i s‖ ≤ u i) :
    DifferentiableOn ℂ (fun s => ∑' i, f i s) W := by
  intro s₀ hs₀
  obtain ⟨ε, hε, u, hu, hfu⟩ := hbd s₀ hs₀
  set r := ε / 4 with hrdef
  have hr : 0 < r := by positivity
  have hsub (s : Fin m → ℂ) (hs : s ∈ ball s₀ r) : closedBall s r ⊆ ball s₀ ε := by
    intro t ht
    rw [mem_closedBall] at ht
    rw [mem_ball] at hs ⊢
    calc dist t s₀ ≤ dist t s + dist s s₀ := dist_triangle t s s₀
      _ < ε := by linarith
  have hd : HasFDerivAt (fun s => ∑' i, f i s) (∑' i, fderiv ℂ (f i) s₀) s₀ :=
    hasFDerivAt_tsum_of_isPreconnected (u := fun i => u i / r) (hu.div_const r) isOpen_ball
      (convex_ball s₀ r).isPreconnected (fun i s _ => (hf i s).hasFDerivAt)
      (fun i s hs => norm_fderiv_le isOpen_univ (hf i).differentiableOn hr (Set.subset_univ _)
        (fun t ht => hfu t (hsub s hs ht) i))
      (mem_ball_self hr) (Summable.of_norm_bounded hu fun i => hfu s₀ (mem_ball_self hε) i)
      (mem_ball_self hr)
  exact hd.differentiableAt.differentiableWithinAt

/-- A parametric integral of functions entire in the parameter `s ∈ ℂᵐ`, with an integrable bound
on a ball around every point of `W` and almost everywhere strongly measurable there, is complex
differentiable on `W`. -/
theorem differentiableOn_integral_of_locally_integrable_bound {m : ℕ} {X : Type*}
    [MeasurableSpace X] (μ : Measure X) (f : (Fin m → ℂ) → X → ℂ) {W : Set (Fin m → ℂ)}
    (hf : ∀ x, Differentiable ℂ fun s => f s x)
    (hbd : ∀ s₀ ∈ W, ∃ ε > 0, ∃ b : X → ℝ, Integrable b μ ∧
      ∀ s ∈ ball s₀ ε, AEStronglyMeasurable (f s) μ ∧ ∀ x, ‖f s x‖ ≤ b x) :
    DifferentiableOn ℂ (fun s => ∫ x, f s x ∂μ) W := by
  intro s₀ hs₀
  obtain ⟨ε, hε, b, hb, hfb⟩ := hbd s₀ hs₀
  set r := ε / 4 with hrdef
  have hr : 0 < r := by positivity
  have hrε : ball s₀ r ⊆ ball s₀ ε := ball_subset_ball (by linarith)
  have hsub (s : Fin m → ℂ) (hs : s ∈ ball s₀ r) : closedBall s r ⊆ ball s₀ ε := by
    intro t ht
    rw [mem_closedBall] at ht
    rw [mem_ball] at hs ⊢
    calc dist t s₀ ≤ dist t s + dist s s₀ := dist_triangle t s s₀
      _ < ε := by linarith
  have hs₀b := hfb s₀ (mem_ball_self hε)
  have hd : HasFDerivAt (fun s => ∫ x, f s x ∂μ)
      (∫ x, fderiv ℂ (fun s => f s x) s₀ ∂μ) s₀ := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F' := fun s x => fderiv ℂ (fun t => f t x) s) (bound := fun x => b x / r)
      (ball_mem_nhds s₀ hr) ?_ ?_ ?_ ?_ (hb.div_const r) ?_
    · exact Filter.eventually_of_mem (ball_mem_nhds s₀ hε) fun s hs => (hfb s hs).1
    · exact hb.mono' hs₀b.1 (Filter.Eventually.of_forall hs₀b.2)
    · exact aestronglyMeasurable_fderiv f hr (fun s hs => (hfb s (hrε hs)).1)
        (fun x => (hf x).differentiableAt)
    · exact Filter.Eventually.of_forall fun x s hs =>
        norm_fderiv_le isOpen_univ (hf x).differentiableOn hr (Set.subset_univ _)
          (fun t ht => (hfb t (hsub s hs ht)).2 x)
    · exact Filter.Eventually.of_forall fun x s _ => (hf x s).hasFDerivAt
  exact hd.differentiableAt.differentiableWithinAt

end Langlands.Analysis.SeveralComplex

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]

/-- On a box `|sᵢ - aᵢ| ≤ δ`, the Iwasawa weight of exponent `s` is bounded by the sum of the
Iwasawa weights at the `2ʳ` vertices `a ± δ` of the box. -/
theorem iwasawaWeight_le_sum_vertices (a : Fin r → ℝ) {δ : ℝ} {s : Fin r → ℝ}
    (hs : ∀ i, |s i - a i| ≤ δ) (g : AdelicGL K r) :
    iwasawaWeight K r s g ≤
      ∑ x : Fin r → Bool, iwasawaWeight K r (fun i => a i + if x i then δ else -δ) g := by
  let y : Fin r → ℝ := fun i => (((iwasawaNorm K r i g : ℝ≥0ˣ) : ℝ≥0) : ℝ)
  have hy (i : Fin r) : 0 < y i :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (iwasawaNorm K r i g).ne_zero)
  show ∏ i, y i ^ s i ≤ ∑ x : Fin r → Bool, ∏ i, y i ^ (a i + if x i then δ else -δ)
  calc ∏ i, y i ^ s i ≤ ∏ i, ∑ b : Bool, y i ^ (a i + if b then δ else -δ) := by
        refine Finset.prod_le_prod₀ (fun i _ => (Real.rpow_pos_of_pos (hy i) _).le) fun i _ => ?_
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
        have h1 := abs_le.mp (hs i)
        rcases le_total 1 (y i) with h | h
        · calc y i ^ s i ≤ y i ^ (a i + δ) := Real.rpow_le_rpow_of_exponent_le h (by linarith)
            _ ≤ _ := le_add_of_nonneg_right (Real.rpow_pos_of_pos (hy i) _).le
        · calc y i ^ s i ≤ y i ^ (a i + -δ) :=
                Real.rpow_le_rpow_of_exponent_ge (hy i) h (by linarith)
            _ ≤ _ := le_add_of_nonneg_left (Real.rpow_pos_of_pos (hy i) _).le
    _ = ∑ x : Fin r → Bool, ∏ i, y i ^ (a i + if x i then δ else -δ) := Fintype.prod_sum _

/-- The vertex of the box of half-width `δ` around `ν₀ ∈ ℂʳ` in the real directions, indexed by
`x : Fin r → Bool`: its coordinate `i` is `ν₀ i + δ` if `x i` is true and `ν₀ i - δ` otherwise. -/
def borelBoxVertex (ν₀ : Fin r → ℂ) (δ : ℝ) (x : Fin r → Bool) : Fin r → ℂ :=
  fun i => ν₀ i + ((if x i then δ else -δ : ℝ) : ℂ)

theorem re_borelBoxVertex (ν₀ : Fin r → ℂ) (δ : ℝ) (x : Fin r → Bool) (i : Fin r) :
    (borelBoxVertex ν₀ δ x i).re = (ν₀ i).re + if x i then δ else -δ := by
  simp only [borelBoxVertex, Complex.add_re, Complex.ofReal_re]

/-- The vertices of the box of half-width `δ ≥ 0` around `ν₀` lie within distance `δ` of `ν₀`. -/
theorem dist_borelBoxVertex_le (ν₀ : Fin r → ℂ) {δ : ℝ} (hδ : 0 ≤ δ) (x : Fin r → Bool) :
    dist (borelBoxVertex ν₀ δ x) ν₀ ≤ δ := by
  rw [dist_eq_norm, pi_norm_le_iff_of_nonneg hδ]
  intro i
  simp only [borelBoxVertex, Pi.sub_apply, add_sub_cancel_left, Complex.norm_real,
    Real.norm_eq_abs]
  split_ifs <;> simp [abs_of_nonneg hδ]

/-- If `|Re νᵢ - Re ν₀ᵢ| ≤ δ` for all `i`, the member at `ν` of a flat family is bounded pointwise by
the sum of the members at the `2ʳ` vertices `borelBoxVertex ν₀ δ x`. -/
theorem norm_flatBorelFamily_le_sum_vertices (p : E →* AdelicGL K r) (f : E → ℂ)
    (ν₀ : Fin r → ℂ) {δ : ℝ} {ν : Fin r → ℂ} (hν : ∀ i, |(ν i).re - (ν₀ i).re| ≤ δ) (e : E) :
    ‖flatBorelFamily p f ν e‖ ≤
      ∑ x : Fin r → Bool, ‖flatBorelFamily p f (borelBoxVertex ν₀ δ x) e‖ := by
  simp only [flatBorelFamily_eq_borelIwasawaHeightCharacter, norm_mul,
    norm_borelIwasawaHeightCharacter, re_borelBoxVertex]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (iwasawaWeight_le_sum_vertices (fun i => (ν₀ i).re) hν (p e))
    (norm_nonneg _)

/-- On the ball of radius `δ` around `ν₀` in `ℂʳ` (sup norm), every coordinate of the real part
moves by at most `δ`. -/
theorem abs_re_sub_le_of_mem_ball {ν₀ ν : Fin r → ℂ} {δ : ℝ} (hν : ν ∈ ball ν₀ δ) (i : Fin r) :
    |(ν i).re - (ν₀ i).re| ≤ δ := by
  rw [← Complex.sub_re]
  calc |(ν i - ν₀ i).re| ≤ ‖ν i - ν₀ i‖ := Complex.abs_re_le_norm _
    _ = ‖(ν - ν₀) i‖ := rfl
    _ ≤ ‖ν - ν₀‖ := norm_le_pi_norm _ i
    _ ≤ δ := by rw [← dist_eq_norm]; exact (mem_ball.mp hν).le

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- **Holomorphy of the Eisenstein series in the range of convergence.** For a section
`f ∈ 𝓕₀(ω)` with real exponent `l`, a flat family `F` through `f` and every `g`, the function
`ν ↦ E(g, F ν)` is complex differentiable on `kpEisensteinConvergenceSet l`. -/
theorem differentiableOn_kpEisensteinSeries_flatBorelFamily {ε : A →* ℂˣ}
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F) (g : D.cocycle.Extension) :
    DifferentiableOn ℂ (fun ν => kpEisensteinSeries D σ (F ν) g)
      (kpEisensteinConvergenceSet l) := by
  let := D.adelicTopology
  obtain rfl := hF.eq_flatBorelFamily
  show DifferentiableOn ℂ (fun ν => ∑' γ : RationalParabolicCosets K (BlockShape.singletons r),
    flatBorelFamily (kpNumberFieldAdelicProjection D) f ν (σ (Quotient.out γ) * g)) _
  refine differentiableOn_tsum_of_locally_summable_bound
    (fun (γ : RationalParabolicCosets K (BlockShape.singletons r)) ν =>
      flatBorelFamily (kpNumberFieldAdelicProjection D) f ν (σ (Quotient.out γ) * g))
    (fun γ => (isFlatBorelFamily_flatBorelFamily _ f).differentiable _) ?_
  intro ν₀ hν₀
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.mp (isOpen_kpEisensteinConvergenceSet l) ν₀ hν₀
  have hδ : 0 < ε' / 2 := by positivity
  have hvert (x : Fin r → Bool) :
      borelBoxVertex ν₀ (ε' / 2) x ∈ kpEisensteinConvergenceSet l :=
    hball (mem_ball.mpr ((dist_borelBoxVertex_le ν₀ hδ.le x).trans_lt (by linarith)))
  choose b hb hbound using fun x => hasSummableBorelMajorants_flatBorelFamily D c hOpen hπ hA σ hσ
    hω hl hf (hvert x) {g} isCompact_singleton
  refine ⟨ε' / 2, hδ, fun γ => ∑ x : Fin r → Bool, b x γ,
    summable_sum fun x _ => hb x, fun ν hν γ => ?_⟩
  exact (norm_flatBorelFamily_le_sum_vertices _ f ν₀ (abs_re_sub_le_of_mem_ball hν) _).trans
    (Finset.sum_le_sum fun x _ => hbound x γ g (Set.mem_singleton g))

/-- **Holomorphy of the intertwining integrals in the range of convergence.** For a finite
coefficient group, a Haar measure `μ` on `𝔸_K` of covolume one, a section `f ∈ 𝓕₀(ω)` with real
exponent `l`, a flat family `F` through `f`, every permutation `w` and every `g`, the function
`ν ↦ I_w (F ν) (g)` is complex differentiable on `kpEisensteinConvergenceSet l`. -/
theorem differentiableOn_borelIntertwiningIntegral_flatBorelFamily [Finite A]
    (hμ : IsCovolumeOneAdeleHaar μ) {ε : A →* ℂˣ}
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {F : (Fin r → ℂ) → D.cocycle.Extension → ℂ}
    (hF : IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F)
    (w : Equiv.Perm (Fin r)) (g : D.cocycle.Extension) :
    letI := D.adelicTopology
    DifferentiableOn ℂ (fun ν => borelIntertwiningIntegral
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w (F ν) g)
      (kpEisensteinConvergenceSet l) := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  obtain rfl := hF.eq_flatBorelFamily
  set U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hint (ν : Fin r → ℂ) (hν : ν ∈ kpEisensteinConvergenceSet l) :
      Integrable (borelIntertwiningIntegrand U w
        (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) g) (Measure.pi fun _ => μ) :=
    (kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily D c hOpen hπ hA σ hσ μ hμ hω hl hf
      (isFlatBorelFamily_flatBorelFamily _ f) hν g).1 w
  show DifferentiableOn ℂ (fun ν => ∫ Y, borelIntertwiningIntegrand U w
    (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) g Y ∂(Measure.pi fun _ => μ)) _
  refine differentiableOn_integral_of_locally_integrable_bound (Measure.pi fun _ => μ)
    (fun ν Y => borelIntertwiningIntegrand U w
      (flatBorelFamily (kpNumberFieldAdelicProjection D) f ν) g Y)
    (fun Y => (isFlatBorelFamily_flatBorelFamily _ f).differentiable _) ?_
  intro ν₀ hν₀
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.mp (isOpen_kpEisensteinConvergenceSet l) ν₀ hν₀
  have hδ : 0 < ε' / 2 := by positivity
  have hvert (x : Fin r → Bool) :
      borelBoxVertex ν₀ (ε' / 2) x ∈ kpEisensteinConvergenceSet l :=
    hball (mem_ball.mpr ((dist_borelBoxVertex_le ν₀ hδ.le x).trans_lt (by linarith)))
  refine ⟨ε' / 2, hδ, fun Y => ∑ x : Fin r → Bool, ‖borelIntertwiningIntegrand U w
      (flatBorelFamily (kpNumberFieldAdelicProjection D) f (borelBoxVertex ν₀ (ε' / 2) x)) g Y‖,
    integrable_finsetSum _ fun x _ => (hint _ (hvert x)).norm, fun ν hν => ⟨?_, fun Y => ?_⟩⟩
  · exact (hint ν (hball (ball_subset_ball (by linarith) hν))).aestronglyMeasurable
  · exact norm_flatBorelFamily_le_sum_vertices _ f ν₀ (abs_re_sub_le_of_mem_ball hν) _

end Langlands.KazhdanPatterson
