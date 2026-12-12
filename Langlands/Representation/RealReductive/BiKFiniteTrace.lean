import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra
import Langlands.Representation.Archimedean.AdmissibleProductTensor
import Langlands.Analysis.OperatorTraceFiniteCompression

/-!
# Integrated operators of compactly supported functions and traces of bi-`K`-finite functions

For a continuous representation `π` of `G` on a Hilbert space, a subgroup `H` with a measure
`μ` finite on compact sets and a function `f` continuous with compact support on `H`, the
vectorwise integrals `∫_H f(h) π(h) x dμ(h)` define a bounded operator. If `π` is admissible
for a subgroup `K` and the left `K`-translates of `f` span a finite-dimensional space, the
operator `π(f) = ∫_G f(g) π(g) dg` has finite rank, so it is trace class.
-/

noncomputable section

open Langlands.Analysis.OperatorIdeals MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

section Integrated

variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The integrated operator is determined by the integrals. -/
theorem HasIntegratedOperator.eq {π : G →* (E →L[ℂ] E)} {H : Subgroup G} [MeasurableSpace H]
    [BorelSpace H] {μ : Measure H} {f : G → ℂ} {T T' : E →L[ℂ] E}
    (hT : HasIntegratedOperator π H μ f T) (hT' : HasIntegratedOperator π H μ f T') :
    T = T' :=
  ContinuousLinearMap.ext fun x => (hT x).2.trans (hT' x).2.symm

/-- The trace of the integrated operator is unique. -/
theorem HasTraceOn.eq {π : G →* (E →L[ℂ] E)} {H : Subgroup G} [MeasurableSpace H]
    [BorelSpace H] {μ : Measure H} {f : G → ℂ} {c c' : ℂ}
    (hc : HasTraceOn π H μ f c) (hc' : HasTraceOn π H μ f c') : c = c' := by
  obtain ⟨T, -, rfl, hT⟩ := hc
  obtain ⟨T', -, rfl, hT'⟩ := hc'
  rw [hT.eq hT']

/-- An operator of finite rank is trace class. -/
theorem isTraceClass_of_finiteDimensional_range (T : E →L[ℂ] E)
    (hT : FiniteDimensional ℂ (LinearMap.range T.toLinearMap)) : IsTraceClass T := by
  let _ : CompleteSpace (LinearMap.range T.toLinearMap) := FiniteDimensional.complete ℂ _
  change IsTraceClass ((LinearMap.range T.toLinearMap).subtypeL.comp T.rangeRestrict)
  exact (operatorTrace_finite_compression (LinearMap.range T.toLinearMap).subtypeL
    T.rangeRestrict).1

omit [CompleteSpace E] in
/-- Each orbit multiplied by a function that is continuous with compact support on `H` is
integrable on `H`. -/
theorem integrable_smul_action (π : G →* (E →L[ℂ] E))
    (hπ : Langlands.Archimedean.IsContinuousRepresentation π) (H : Subgroup G)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsFiniteMeasureOnCompacts μ]
    {f : G → ℂ} (hf : Continuous fun h : H => f h) (hfc : HasCompactSupport fun h : H => f h)
    (x : E) : Integrable (fun h : H => f (h : G) • π (h : G) x) μ := by
  have hπx : Continuous fun h : H => π (h : G) x :=
    hπ.comp (continuous_subtype_val.prodMk continuous_const)
  exact (hf.smul hπx).integrable_of_hasCompactSupport hfc.smul_right

/-- **The bounded integrated operator.** For a continuous representation `π`, a measure `μ`
on `H` finite on compact sets and `f` continuous with compact support on `H`, the vectorwise
integrals `x ↦ ∫_H f(h) π(h) x dμ(h)` form a bounded operator. -/
theorem exists_hasIntegratedOperator (π : G →* (E →L[ℂ] E))
    (hπ : Langlands.Archimedean.IsContinuousRepresentation π) (H : Subgroup G)
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [IsFiniteMeasureOnCompacts μ]
    {f : G → ℂ} (hf : Continuous fun h : H => f h) (hfc : HasCompactSupport fun h : H => f h) :
    ∃ T : E →L[ℂ] E, HasIntegratedOperator π H μ f T := by
  have hint := integrable_smul_action π hπ H μ hf hfc
  let T : E →ₗ[ℂ] E :=
    { toFun := fun x => ∫ h : H, f (h : G) • π (h : G) x ∂μ
      map_add' := fun x y => by
        simp only [map_add, smul_add]
        exact integral_add (hint x) (hint y)
      map_smul' := fun c x => by
        simp only [map_smul, RingHom.id_apply]
        simp_rw [smul_comm (f _) c, integral_smul] }
  let s := tsupport fun h : H => f h
  let actionOnSupport : s → E →L[ℂ] E := fun h => π (h.val : G)
  obtain ⟨bound, hbound⟩ := banach_steinhaus (g := actionOnSupport) (fun x => by
    have hπx : Continuous fun h : H => π (h : G) x :=
      hπ.comp (continuous_subtype_val.prodMk continuous_const)
    obtain ⟨k, hk⟩ := hfc.exists_bound_of_continuousOn hπx.continuousOn
    exact ⟨k, fun h => hk h.val h.property⟩)
  let bound₀ : ℝ := max bound 0
  have hbound₀ (h : H) (hh : h ∈ s) : ‖π (h : G)‖ ≤ bound₀ :=
    (hbound ⟨h, hh⟩).trans (le_max_left _ _)
  have hnorm : Integrable (fun h : H => ‖f (h : G)‖) μ :=
    hf.norm.integrable_of_hasCompactSupport (hfc.comp_left norm_zero)
  refine ⟨T.mkContinuousOfExistsBound ⟨(∫ h : H, ‖f (h : G)‖ ∂μ) * bound₀, fun x => ?_⟩,
    fun x => ⟨hint x, rfl⟩⟩
  change ‖∫ h : H, f (h : G) • π (h : G) x ∂μ‖ ≤ _
  calc
    _ ≤ ∫ h : H, ‖f (h : G)‖ * (bound₀ * ‖x‖) ∂μ := by
      apply norm_integral_le_of_norm_le (hnorm.mul_const _)
      filter_upwards with h
      rw [norm_smul]
      by_cases hh : f (h : G) = 0
      · simp [hh]
      · have hop := (π (h : G)).le_opNorm x
        have hsupport : h ∈ s := subset_tsupport _ hh
        exact mul_le_mul_of_nonneg_left
          (hop.trans (mul_le_mul_of_nonneg_right (hbound₀ h hsupport) (norm_nonneg x)))
          (norm_nonneg _)
    _ = _ := by rw [integral_mul_const, mul_assoc]

end Integrated

section Top

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
/-- A function continuous with compact support on `G` is continuous with compact support on
the subgroup `⊤`. -/
theorem continuous_hasCompactSupport_top {f : G → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    (Continuous fun h : (⊤ : Subgroup G) => f h) ∧
      HasCompactSupport fun h : (⊤ : Subgroup G) => f h := by
  refine ⟨hf.comp continuous_subtype_val, ?_⟩
  have hcl : IsClosed ((⊤ : Subgroup G) : Set G) := by
    rw [Subgroup.coe_top]
    exact isClosed_univ
  exact hfc.comp_isClosedEmbedding hcl.isClosedEmbedding_subtypeVal

/-- The continuous functions with compact support on `G`, as a complex subspace. -/
def continuousCompactSupport : Submodule ℂ (G → ℂ) where
  carrier := {f | Continuous f ∧ HasCompactSupport f}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨continuous_const, HasCompactSupport.zero⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, hf.2.smul_left⟩

/-- **The span of the left `K`-translates** `g ↦ f(k⁻¹ g)` of `f`. -/
def leftTranslateSpan (K : Subgroup G) (f : G → ℂ) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ (Set.range fun k : K => fun g : G => f ((k : G)⁻¹ * g))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem leftTranslate_mem_leftTranslateSpan (K : Subgroup G) (f : G → ℂ) (k : K) {φ : G → ℂ}
    (hφ : φ ∈ leftTranslateSpan K f) :
    (fun g : G => φ ((k : G)⁻¹ * g)) ∈ leftTranslateSpan K f := by
  let L : (G → ℂ) →ₗ[ℂ] (G → ℂ) :=
    { toFun := fun φ g => φ ((k : G)⁻¹ * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hle : leftTranslateSpan K f ≤ (leftTranslateSpan K f).comap L := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k', rfl⟩
    refine Submodule.subset_span ⟨k * k', ?_⟩
    funext g
    simp [L, mul_inv_rev, mul_assoc]
  exact hle hφ

theorem leftTranslateSpan_le_continuousCompactSupport (K : Subgroup G) {f : G → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    leftTranslateSpan K f ≤ continuousCompactSupport := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  refine ⟨hf.comp (continuous_const.mul continuous_id), ?_⟩
  exact hfc.comp_homeomorph (Homeomorph.mulLeft ((k : G)⁻¹))

/-- **Left translation by `K`** on the span of the left `K`-translates of `f`:
`(k · φ)(g) = φ(k⁻¹ g)`. -/
def leftTranslateRep (K : Subgroup G) (f : G → ℂ) :
    Representation ℂ K (leftTranslateSpan K f) where
  toFun k :=
    { toFun := fun φ => ⟨fun g => (φ : G → ℂ) ((k : G)⁻¹ * g),
        leftTranslate_mem_leftTranslateSpan K f k φ.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun φ => Subtype.ext (funext fun g => by simp)
  map_mul' k k' := LinearMap.ext fun φ => Subtype.ext (funext fun g => by
    simp [mul_inv_rev, mul_assoc])

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem leftTranslateRep_apply (K : Subgroup G) (f : G → ℂ) (k : K)
    (φ : leftTranslateSpan K f) (g : G) :
    (leftTranslateRep K f k φ : G → ℂ) g = (φ : G → ℂ) ((k : G)⁻¹ * g) :=
  rfl

/-- On a finite-dimensional space of functions the evaluations span the dual space. -/
theorem span_range_eval_eq_top {X : Type*} (E : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ E] :
    Submodule.span ℂ
      (Set.range fun x : X => (LinearMap.proj x ∘ₗ E.subtype : Module.Dual ℂ E)) = ⊤ := by
  set W := Submodule.span ℂ
    (Set.range fun x : X => (LinearMap.proj x ∘ₗ E.subtype : Module.Dual ℂ E))
  have hW : W.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro φ hφ
    rw [Submodule.mem_dualCoannihilator] at hφ
    have h0 : (φ : X → ℂ) = 0 := funext fun x => hφ _ (Submodule.subset_span ⟨x, rfl⟩)
    exact (Submodule.mem_bot ℂ).mpr (Subtype.ext h0)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), hW,
    Submodule.dualAnnihilator_bot]

/-- The linear functionals of the translate span have continuous matrix coefficients along
the `K`-translation. -/
theorem continuous_leftTranslateRep (K : Subgroup G) {f : G → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hfin : (leftTranslateSpan K f).FG)
    (φ : leftTranslateSpan K f) (ℓ : leftTranslateSpan K f →ₗ[ℂ] ℂ) :
    Continuous fun k => ℓ (leftTranslateRep K f k φ) := by
  have : FiniteDimensional ℂ (leftTranslateSpan K f) := Module.Finite.iff_fg.mpr hfin
  have hφ : Continuous (φ : G → ℂ) :=
    (leftTranslateSpan_le_continuousCompactSupport K hf hfc φ.2).1
  have hℓ : ℓ ∈ Submodule.span ℂ (Set.range fun x : G =>
      (LinearMap.proj x ∘ₗ (leftTranslateSpan K f).subtype :
        Module.Dual ℂ (leftTranslateSpan K f))) := by
    rw [span_range_eval_eq_top]
    trivial
  induction hℓ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    exact hφ.comp (continuous_subtype_val.inv.mul continuous_const)
  | zero => exact continuous_const
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.const_smul a

end Top

section Admissible

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Finite rank of `π(f)` for a left `K`-finite `f`.** Let `π` be a Hilbert representation
admissible for `K`, `μ` a left invariant measure on `G` (as the subgroup `⊤`) finite on compact
sets, and `f` continuous with compact support whose left `K`-translates span a
finite-dimensional space. Then `π(f) = ∫ f(g) π(g) dμ(g)` has finite rank, so it is trace
class. -/
theorem exists_hasTraceOn_of_leftTranslateSpan_fg (V : HilbertRepresentation G)
    (K : Subgroup G) (hadm : IsAdmissibleLC V.action K)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    (μ : Measure (⊤ : Subgroup G)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    {f : G → ℂ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hfin : (leftTranslateSpan K f).FG) :
    ∃ c, HasTraceOn V.action ⊤ μ f c := by
  have : FiniteDimensional ℂ (leftTranslateSpan K f) := Module.Finite.iff_fg.mpr hfin
  have hE := leftTranslateSpan_le_continuousCompactSupport K hf hfc
  have hint (φ : leftTranslateSpan K f) (x : V.Space) :
      Integrable (fun h : (⊤ : Subgroup G) => (φ : G → ℂ) h • V.action h x) μ := by
    have h := continuous_hasCompactSupport_top (hE φ.2).1 (hE φ.2).2
    exact integrable_smul_action V.action V.continuous_action ⊤ μ h.1 h.2 x
  let e : leftTranslateSpan K f →ₗ[ℂ] (V.Space → V.Space) :=
    { toFun := fun φ x => ∫ h : (⊤ : Subgroup G), (φ : G → ℂ) h • V.action h x ∂μ
      map_add' := fun φ ψ => by
        funext x
        simp only [Submodule.coe_add, Pi.add_apply, add_smul]
        exact integral_add (hint φ x) (hint ψ x)
      map_smul' := fun c φ => by
        funext x
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact integral_smul c _ }
  let ρ : Representation ℂ K V.Space := V.toFrechet.linearRepresentation.comp K.subtype
  have he : ∀ (k : K) (φ : leftTranslateSpan K f) (x : V.Space),
      e (leftTranslateRep K f k φ) x = ρ k (e φ x) := by
    intro k φ x
    let k' : (⊤ : Subgroup G) := ⟨k, Subgroup.mem_top _⟩
    change ∫ h : (⊤ : Subgroup G), (φ : G → ℂ) ((k : G)⁻¹ * h) • V.action h x ∂μ =
      V.action k (∫ h : (⊤ : Subgroup G), (φ : G → ℂ) h • V.action h x ∂μ)
    rw [← integral_mul_left_eq_self _ k', ← (V.action (k : G)).integral_comp_comm (hint φ x)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun h => ?_)
    simp [k', map_smul, map_mul]
  have hadm' : Langlands.Archimedean.IsAdmissibleGKModule ρ := hadm
  let w : leftTranslateSpan K f := ⟨f, Submodule.subset_span ⟨1, by simp⟩⟩
  have hw : FiniteVectors.IsFiniteVector (leftTranslateRep K f) w := by
    unfold FiniteVectors.IsFiniteVector
    infer_instance
  have hfd := Langlands.Archimedean.finiteDimensional_span_range_of_compactCoordinates
    (leftTranslateRep K f) ρ hadm' (continuous_leftTranslateRep K hf hfc hfin) e he w hw
  obtain ⟨hcont, hcomp⟩ := continuous_hasCompactSupport_top hf hfc
  obtain ⟨T, hT⟩ := exists_hasIntegratedOperator V.action V.continuous_action ⊤ μ hcont hcomp
  refine ⟨operatorTrace T, T, isTraceClass_of_finiteDimensional_range T ?_, rfl, hT⟩
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ (Set.range (e w)))
  rintro _ ⟨x, rfl⟩
  exact Submodule.subset_span ⟨x, (hT x).2.symm⟩

end Admissible

section BiKFinite

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A smooth test function is continuous with compact support. -/
theorem continuous_hasCompactSupport_of_mem_smoothTestFunctions (R : RealReductiveGroup 𝔸 G)
    {f : G → ℂ} (hf : f ∈ R.smoothTestFunctions) : Continuous f ∧ HasCompactSupport f := by
  obtain ⟨hsmooth, hcompact⟩ := (R.mem_smoothTestFunctions).mp hf
  refine ⟨?_, hcompact⟩
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  exact hsmooth.continuous

/-- The left `K`-translates of a bi-`K`-finite test function span a finite-dimensional
space. -/
theorem leftTranslateSpan_fg_of_mem_biKFiniteTestFunctions (R : RealReductiveGroup 𝔸 G)
    {f : G → ℂ} (hf : f ∈ R.biKFiniteTestFunctions) :
    (leftTranslateSpan R.maximalCompact f).FG := by
  obtain ⟨-, W, hW, hfW⟩ := hf
  have : FiniteDimensional ℂ W := Module.Finite.iff_fg.mpr hW
  have hle : leftTranslateSpan R.maximalCompact f ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    simpa using hfW (k⁻¹, 1)
  have : FiniteDimensional ℂ (leftTranslateSpan R.maximalCompact f) :=
    Submodule.finiteDimensional_of_le hle
  exact Module.Finite.iff_fg.mp inferInstance

/-- **Bi-`K`-finite test functions act by trace-class operators** on every Hilbert
representation admissible for `K = R.maximalCompact`. -/
theorem exists_hasTraceOn_of_mem_biKFiniteTestFunctions (R : RealReductiveGroup 𝔸 G)
    (V : HilbertRepresentation G) (hadm : IsAdmissibleLC V.action R.maximalCompact)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    (μ : Measure (⊤ : Subgroup G)) [μ.IsHaarMeasure] {f : G → ℂ}
    (hf : f ∈ R.biKFiniteTestFunctions) :
    ∃ c, HasTraceOn V.action ⊤ μ f c := by
  obtain ⟨hcont, hcomp⟩ := continuous_hasCompactSupport_of_mem_smoothTestFunctions R hf.1
  exact exists_hasTraceOn_of_leftTranslateSpan_fg V R.maximalCompact hadm μ hcont hcomp
    (leftTranslateSpan_fg_of_mem_biKFiniteTestFunctions R hf)

end BiKFinite

end Langlands.RealReductive
