import Langlands.Representation.RealReductive.IndexMeasureTraceProof
import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra

/-!
# Traces of `K`-finite measures on `K`

Let `K` be a compact group with Haar probability measure `dk` and `π` a jointly continuous
representation of `K` on a Hilbert space all of whose spaces of intertwiners from continuous matrix
representations are finite-dimensional (an admissible representation). For a continuous function
`φ` on `K` whose left translates span a finite-dimensional space, the operator
`∫_K φ(k) π(k) dk` is trace class.

* `densityIntegral`: the bounded operator `x ↦ ∫_K φ(k) π(k) x dk` of a continuous `φ`.
* `densityIntegral_mem`: if `φ(k) = ∑_{a,b} c_{ab} τ(k⁻¹)_{ab}` for a continuous matrix
  representation `τ`, the operator takes values in the finite-dimensional space spanned by the
  values of the intertwiners from `τ` into `π` (`CompactCharacterTrace.valueSpace`), so it is
  trace class (`exists_isTraceClass_of_matrixCoefficient`).
* `exists_matrixCoefficient`: a continuous `φ` on `K` whose left translates span a
  finite-dimensional space is such a matrix coefficient, for the representation of `K` by left
  translation on the span of these translates in `C(K, ℂ)`.
* `exists_hasTraceOn_maximalCompact_of_isKFiniteDensity`: for an admissible Hilbert
  representation `π` of a real reductive group and a `K`-finite density `h` on `K`, the operator
  `∫_K h(k) π(k) dk` is trace class.
-/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals Matrix

set_option autoImplicit false

namespace Langlands.Analysis.CompactCharacterTrace

section DensityIntegral

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsProbabilityMeasure μ]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : K →* (H →L[ℂ] H))

omit [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [CompleteSpace H] in
theorem continuous_densityIntegrand (hπ : Continuous fun p : K × H => π p.1 p.2) {φ : K → ℂ}
    (hφ : Continuous φ) (x : H) : Continuous fun k => φ k • π k x :=
  hφ.smul (hπ.comp (continuous_id.prodMk continuous_const))

/-- **The operator `∫_K φ(k) π(k) dk`** of a continuous function `φ` on `K`, as a bounded
operator. -/
def densityIntegral (hπ : Continuous fun p : K × H => π p.1 p.2) {φ : K → ℂ}
    (hφ : Continuous φ) : H →L[ℂ] H := by
  let T : H →ₗ[ℂ] H :=
    { toFun := fun x => ∫ k, φ k • π k x ∂μ
      map_add' := fun x y => by
        simp only [map_add, smul_add]
        exact integral_add (integrable_of_continuous μ (continuous_densityIntegrand π hπ hφ x))
          (integrable_of_continuous μ (continuous_densityIntegrand π hπ hφ y))
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply]
        simp_rw [smul_comm (φ _) c]
        exact integral_smul c _ }
  refine T.mkContinuousOfExistsBound ?_
  obtain ⟨B, hB⟩ := banach_steinhaus (g := fun k : K => π k) fun x => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (hπ.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousOn
    exact ⟨C, fun k => hC k (Set.mem_univ k)⟩
  obtain ⟨Ct, hCt⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨Ct * B, fun x => ?_⟩
  change ‖∫ k, φ k • π k x ∂μ‖ ≤ _
  refine (norm_integral_le_of_norm_le_const (C := Ct * B * ‖x‖)
    (Filter.Eventually.of_forall fun k => ?_)).trans (by simp)
  rw [norm_smul, mul_assoc]
  exact mul_le_mul (hCt k (Set.mem_univ k)) ((π k).le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_right (hB k) (norm_nonneg x))) (norm_nonneg _)
    ((norm_nonneg _).trans (hCt k (Set.mem_univ k)))

omit [IsTopologicalGroup K] in
theorem densityIntegral_apply (hπ : Continuous fun p : K × H => π p.1 p.2) {φ : K → ℂ}
    (hφ : Continuous φ) (x : H) :
    densityIntegral μ π hπ hφ x = ∫ k, φ k • π k x ∂μ := rfl

theorem mulVec_basisVec_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (a b : Fin d) :
    (M *ᵥ basisVec b) a = M a b := by
  simp [Matrix.mulVec, dotProduct, basisVec]

/-- **The operator of a matrix coefficient takes values in the values of the intertwiners.** If
`φ(k) = ∑_{a,b} c_{ab} τ(k⁻¹)_{ab}`, then `∫_K φ(k) π(k) x dk = ∑_{a,b} c_{ab} (avg (C_a x)) e_b`
lies in `valueSpace π τ`. -/
theorem densityIntegral_mem [μ.IsMulLeftInvariant] (hπ : Continuous fun p : K × H => π p.1 p.2)
    {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ) (c : Fin d → Fin d → ℂ)
    {φ : K → ℂ} (hφ : Continuous φ) (hφτ : ∀ k, φ k = ∑ a, ∑ b, c a b * τ k⁻¹ a b) (x : H) :
    densityIntegral μ π hπ hφ x ∈ valueSpace π τ := by
  have hcont : ∀ a b, Continuous fun k => (τ k⁻¹ *ᵥ basisVec b) a • π k x := fun a b =>
    ((continuous_apply a).comp ((hτ.comp continuous_inv).matrix_mulVec continuous_const)).smul
      (hπ.comp (continuous_id.prodMk continuous_const))
  have heq : densityIntegral μ π hπ hφ x =
      ∑ a, ∑ b, c a b • avg π τ μ hπ hτ (coordSmul a x) (basisVec b) := by
    rw [densityIntegral_apply]
    simp only [avg_apply, coordSmul_apply, map_smul]
    have hpt : ∀ k, φ k • π k x =
        ∑ a, ∑ b, c a b • ((τ k⁻¹ *ᵥ basisVec b) a • π k x) := fun k => by
      rw [hφτ k, Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mulVec_basisVec_apply, smul_smul]
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ
      (f := fun a k => ∑ b, c a b • ((τ k⁻¹ *ᵥ basisVec b) a • π k x))
      fun a _ => integrable_finsetSum _ fun b _ =>
        (integrable_of_continuous μ (hcont a b)).smul (c a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum Finset.univ
      (f := fun b k => c a b • ((τ k⁻¹ *ᵥ basisVec b) a • π k x))
      fun b _ => (integrable_of_continuous μ (hcont a b)).smul (c a b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_smul]
  rw [heq]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (apply_mem_valueSpace π τ (avgI π τ μ hπ hτ (coordSmul a x)) b)

/-- **Matrix coefficients integrate to trace-class operators.** If the intertwiners from the
continuous matrix representation `τ` into `π` form a finite-dimensional space and
`φ(k) = ∑_{a,b} c_{ab} τ(k⁻¹)_{ab}`, then `∫_K φ(k) π(k) dk` is trace class. -/
theorem exists_isTraceClass_of_matrixCoefficient [μ.IsMulLeftInvariant]
    (hπ : Continuous fun p : K × H => π p.1 p.2) {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ)
    (hτ : Continuous τ) [FiniteDimensional ℂ (intertwinersOf π d τ)] (c : Fin d → Fin d → ℂ)
    {φ : K → ℂ} (hφ : Continuous φ) (hφτ : ∀ k, φ k = ∑ a, ∑ b, c a b * τ k⁻¹ a b) :
    ∃ T : H →L[ℂ] H, IsTraceClass T ∧ ∀ x : H,
      Integrable (fun k => φ k • π k x) μ ∧ T x = ∫ k, φ k • π k x ∂μ :=
  ⟨densityIntegral μ π hπ hφ,
    isTraceClass_of_range_le (valueSpace π τ) _ (densityIntegral_mem μ π hπ τ hτ c hφ hφτ),
    fun x => ⟨integrable_of_continuous μ (continuous_densityIntegrand π hπ hφ x), rfl⟩⟩

end DensityIntegral

section MatrixCoefficient

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- Left translation `ψ ↦ (x ↦ ψ(k⁻¹ x))` on `C(K, ℂ)`. -/
def leftTranslate (k : K) : C(K, ℂ) →ₗ[ℂ] C(K, ℂ) where
  toFun ψ := ψ.comp ⟨fun x => k⁻¹ * x, continuous_const.mul continuous_id⟩
  map_add' _ _ := ContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousMap.ext fun _ => rfl

@[simp] theorem leftTranslate_apply (k : K) (ψ : C(K, ℂ)) (x : K) :
    leftTranslate k ψ x = ψ (k⁻¹ * x) := rfl

/-- The translate `x ↦ φ(k x)` of a continuous `φ`, as an element of `C(K, ℂ)`. -/
def translate {φ : K → ℂ} (hφ : Continuous φ) (k : K) : C(K, ℂ) :=
  ⟨fun x => φ (k * x), hφ.comp (continuous_const.mul continuous_id)⟩

@[simp] theorem translate_apply {φ : K → ℂ} (hφ : Continuous φ) (k x : K) :
    translate hφ k x = φ (k * x) := rfl

/-- The span of the translates `x ↦ φ(k x)` in `C(K, ℂ)`. -/
def translateSpan {φ : K → ℂ} (hφ : Continuous φ) : Submodule ℂ C(K, ℂ) :=
  Submodule.span ℂ (Set.range (translate hφ))

theorem leftTranslate_mem_translateSpan {φ : K → ℂ} (hφ : Continuous φ) (k : K)
    {ψ : C(K, ℂ)} (hψ : ψ ∈ translateSpan hφ) : leftTranslate k ψ ∈ translateSpan hφ := by
  have hmap : (translateSpan hφ).map (leftTranslate k) ≤ translateSpan hφ := by
    rw [translateSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨j * k⁻¹, ContinuousMap.ext fun x => ?_⟩
    simp [mul_assoc]
  exact hmap (Submodule.mem_map_of_mem hψ)

/-- The representation of `K` by left translation on the span of the translates of `φ`. -/
def translateRep {φ : K → ℂ} (hφ : Continuous φ) : Representation ℂ K (translateSpan hφ) where
  toFun k := (leftTranslate k).restrict fun _ hψ => leftTranslate_mem_translateSpan hφ k hψ
  map_one' := LinearMap.ext fun ψ => Subtype.ext (ContinuousMap.ext fun x => by simp)
  map_mul' k k' := LinearMap.ext fun ψ => Subtype.ext (ContinuousMap.ext fun x => by
    simp [mul_assoc])

@[simp] theorem coe_translateRep_apply {φ : K → ℂ} (hφ : Continuous φ) (k : K)
    (ψ : translateSpan hφ) (x : K) :
    ((translateRep hφ k ψ : translateSpan hφ) : C(K, ℂ)) x = (ψ : C(K, ℂ)) (k⁻¹ * x) := rfl

theorem fg_translateSpan {φ : K → ℂ} (hφ : Continuous φ)
    (hfg : (Submodule.span ℂ (Set.range fun k : K => fun x : K => φ (k * x))).FG) :
    (translateSpan hφ).FG := by
  refine Submodule.fg_of_fg_map_injective (ContinuousMap.coeFnLinearMap ℂ)
    DFunLike.coe_injective ?_
  have : (translateSpan hφ).map (ContinuousMap.coeFnLinearMap ℂ) =
      Submodule.span ℂ (Set.range fun k : K => fun x : K => φ (k * x)) := by
    rw [translateSpan, Submodule.map_span, ← Set.range_comp]
    rfl
  rw [this]
  exact hfg

theorem continuous_translateRep_apply [CompactSpace K] {φ : K → ℂ} (hφ : Continuous φ)
    [FiniteDimensional ℂ (translateSpan hφ)] (w : translateSpan hφ)
    (ℓ : translateSpan hφ →ₗ[ℂ] ℂ) : Continuous fun k => ℓ (translateRep hφ k w) := by
  let F : C(K × K, ℂ) :=
    ⟨fun p => (w : C(K, ℂ)) (p.1⁻¹ * p.2),
      (w : C(K, ℂ)).continuous.comp (continuous_fst.inv.mul continuous_snd)⟩
  have hF : Continuous fun k => leftTranslate k (w : C(K, ℂ)) := by
    have : (fun k => leftTranslate k (w : C(K, ℂ))) = ⇑F.curry := by
      funext k
      exact ContinuousMap.ext fun x => rfl
    rw [this]
    exact F.curry.continuous
  exact (LinearMap.continuous_of_finiteDimensional ℓ).comp (hF.subtype_mk _)

/-- **`K`-finite functions are matrix coefficients.** A continuous function `φ` on a compact
group `K` whose left translates `x ↦ φ(k x)` span a finite-dimensional space is a matrix
coefficient `φ(k) = ∑_{a,b} c_{ab} τ(k⁻¹)_{ab}` of a continuous matrix representation `τ` of
`K`. -/
theorem exists_matrixCoefficient [CompactSpace K] {φ : K → ℂ} (hφ : Continuous φ)
    (hfg : (Submodule.span ℂ (Set.range fun k : K => fun x : K => φ (k * x))).FG) :
    ∃ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ ∧
      ∃ c : Fin d → Fin d → ℂ, ∀ k, φ k = ∑ a, ∑ b, c a b * τ k⁻¹ a b := by
  have : FiniteDimensional ℂ (translateSpan hφ) :=
    Module.Finite.iff_fg.mpr (fg_translateSpan hφ hfg)
  let B : Module.Basis (Fin (Module.finrank ℂ (translateSpan hφ))) ℂ (translateSpan hφ) :=
    Module.finBasis ℂ (translateSpan hφ)
  let ρ := translateRep hφ
  have hτ : Continuous (RealReductive.matrixRep B ρ) :=
    continuous_pi fun i => continuous_pi fun j => by
      simpa [RealReductive.matrixRep_apply, LinearMap.toMatrix_apply,
        Module.Basis.coord_apply] using continuous_translateRep_apply hφ (B j) (B.coord i)
  let φ₀ : translateSpan hφ := ⟨translate hφ 1, Submodule.subset_span ⟨1, rfl⟩⟩
  refine ⟨_, RealReductive.matrixRep B ρ, hτ,
    fun a b => B.repr φ₀ b * (B a : C(K, ℂ)) 1, fun k => ?_⟩
  have h1 : φ k = ((ρ k⁻¹ φ₀ : translateSpan hφ) : C(K, ℂ)) 1 := by
    simp [ρ, φ₀]
  have h3 : ∀ a, B.repr (ρ k⁻¹ φ₀) a =
      ∑ b, RealReductive.matrixRep B ρ k⁻¹ a b * B.repr φ₀ b := fun a => by
    rw [RealReductive.matrixRep_apply, ← LinearMap.toMatrix_mulVec_repr B B (ρ k⁻¹) φ₀]
    rfl
  rw [h1, ← B.sum_repr (ρ k⁻¹ φ₀)]
  simp only [Submodule.coe_sum, Submodule.coe_smul, ContinuousMap.coe_sum,
    Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, h3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end MatrixCoefficient

end Langlands.Analysis.CompactCharacterTrace

namespace Langlands.RealReductive

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **`K`-finite measures on `K` have traces on admissible representations.** For an admissible
Hilbert representation `π` of `G` and a `K`-finite density `h` on `K = R.maximalCompact`, the
operator `∫_K h(k) π(k) dk` (`dk` the Haar measure of mass one) is trace class. -/
theorem exists_hasTraceOn_maximalCompact_of_isKFiniteDensity (R : RealReductiveGroup 𝔸 G)
    (V : HilbertRepresentation.{v, w} G) (hadm : IsAdmissibleLC V.action R.maximalCompact)
    {h : G → ℂ} (hh : R.IsKFiniteDensity h) :
    ∃ c : ℂ, HasTraceOn V.action R.maximalCompact R.maximalCompactHaar h c := by
  obtain ⟨d, τ, hτ, c, hc⟩ :=
    Analysis.CompactCharacterTrace.exists_matrixCoefficient (φ := fun k : R.maximalCompact => h k)
      hh.1 hh.2
  have hπ : Continuous fun p : R.maximalCompact × V.Space =>
      (V.action.comp R.maximalCompact.subtype) p.1 p.2 :=
    V.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have : FiniteDimensional ℂ
      (Analysis.intertwinersOf (V.action.comp R.maximalCompact.subtype) d τ) :=
    finiteDimensional_intertwinersOf R V.toFrechet hadm d τ hτ
  obtain ⟨T, hT, hT'⟩ :=
    Analysis.CompactCharacterTrace.exists_isTraceClass_of_matrixCoefficient
      R.maximalCompactHaar _ hπ τ hτ c hh.1 hc
  exact ⟨operatorTrace T, T, hT, rfl, hT'⟩

end Langlands.RealReductive
