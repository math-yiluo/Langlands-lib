import Langlands.Representation.RealReductive.DiscreteSeriesSelfPairing
import Langlands.Representation.RealReductive.TemperedCharacterTraceOrderZeroReductionProof
import Langlands.Representation.RealReductive.TraceSubquotient

/-! # Evaluation of a discrete series character on its inverse diagonal coefficient -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Archimedean Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace ContDiff Manifold

namespace Langlands.RealReductive

universe u v w

namespace OrderZero

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H L : Subgroup G} (h : L ≤ H) [MeasurableSpace H] [BorelSpace H]
  (μ : Measure H) [μ.IsHaarMeasure] (π : HilbertRepresentation G)

/-- A common trace compression with a prescribed compact-finite vector. The sum
of the squared coordinates of that vector is its full squared norm. -/
theorem common_trace_with_vector (η : Representation ℂ L E)
    (hc : ∀ (x : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun k => ℓ (η k x))
    (ha : Archimedean.IsAdmissible π.action L)
    (z : π.Space) (hz : z ∈ kFiniteVectors (linearRepresentation π.action) L) :
    ∃ (n : ℕ) (v : Fin n → π.Space), (∑ i, ‖⟪v i, z⟫_ℂ‖ ^ 2) = ‖z‖ ^ 2 ∧
      (∀ i, v i ∈ kFiniteVectors (linearRepresentation π.action) L) ∧
      ∀ F : E →ₗ[ℂ] (H → ℂ), (∀ x, Continuous (F x) ∧ HasCompactSupport (F x)) →
        (∀ k x g, F (η k x) g = F x ((Subgroup.inclusion h k)⁻¹ * g)) →
        ∀ x (T : π.Space →L[ℂ] π.Space),
          (∀ y, T y = ∫ g : H, F x g • π.action (g : G) y ∂μ) →
          operatorTrace T = ∑ i, ∫ g : H, F x g * ⟪v i, π.action (g : G) (v i)⟫_ℂ ∂μ := by
  let ρ := (linearRepresentation π.action).comp L.subtype
  obtain ⟨U, hU, hstable, hmem⟩ := common_space η ρ hc ha
  have hUK : U ≤ kFiniteVectors (linearRepresentation π.action) L := by
    intro y hy
    rw [mem_kFiniteVectors_iff]
    apply Submodule.finiteDimensional_of_le (S₂ := U)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact hstable k _ hy
  let W := U ⊔ Submodule.span ℂ {z}
  have hWK : W ≤ kFiniteVectors (linearRepresentation π.action) L :=
    sup_le hUK (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz))
  have hzW : z ∈ W := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have : FiniteDimensional ℂ W := by unfold W; infer_instance
  let : CompleteSpace W := FiniteDimensional.complete ℂ _
  let b := stdOrthonormalBasis ℂ W
  let v := fun i => (b i : π.Space)
  refine ⟨_, v, b.sum_sq_norm_inner_right ⟨z, hzW⟩, fun i => hWK (b i).property, ?_⟩
  intro F hF he x T hT
  have hi (z : E) (y : π.Space) : Integrable (fun g : H => F z g • π.action (g : G) y) μ :=
    ((hF z).1.smul (π.continuous_action.comp
      (continuous_subtype_val.prodMk continuous_const))).integrable_of_hasCompactSupport
        (hF z).2.smul_right
  have hTW (y : π.Space) : T y ∈ W := by
    let A : E →ₗ[ℂ] π.Space :=
      { toFun := fun z => ∫ g : H, F z g • π.action (g : G) y ∂μ
        map_add' := fun z t => by
          simp only [map_add, Pi.add_apply, add_smul]
          exact integral_add (hi z y) (hi t y)
        map_smul' := fun c z => by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
          exact integral_smul c _ }
    rw [hT]
    apply Submodule.mem_sup_left
    refine hmem A (fun k z => ?_) x
    change (∫ g : H, F (η k z) g • π.action (g : G) y ∂μ) =
      π.action (k : G) (∫ g : H, F z g • π.action (g : G) y ∂μ)
    rw [← integral_mul_left_eq_self _ (Subgroup.inclusion h k),
      ← (π.action (k : G)).integral_comp_comm (hi z y)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun g => by simp [he, map_mul])
  let p := T.codRestrict W hTW
  change operatorTrace (W.subtypeL.comp p) = _
  rw [(operatorTrace_finite_compression W.subtypeL p).2, operatorTrace_eq_sum_diagonal b]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪v i, T (v i)⟫_ℂ = _
  rw [hT, ← integral_inner (hi x (v i))]
  simp only [inner_smul_right]

end OrderZero

open RealReductiveGroup


variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {π : HilbertRepresentation.{v,w} G} {x : π.Space} {Θ : R.zeroGroup → ℂ}

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem integral_trace_difference {H : Type*} [MeasurableSpace H] {μ : Measure H} {n : ℕ}
    {f Θ : H → ℂ} (c : Fin n → H → ℂ) (h : Integrable (fun g => f g * Θ g) μ)
    (hc : ∀ i, Integrable (fun g => f g * c i g) μ) :
    Integrable (fun g => f g * (Θ g - ∑ i, c i g)) μ ∧
      (∫ g, f g * (Θ g - ∑ i, c i g) ∂μ) =
        (∫ g, f g * Θ g ∂μ) - ∑ i, ∫ g, f g * c i g ∂μ := by
  have hs := integrable_finsetSum Finset.univ (fun i _ => hc i)
  simp only [mul_sub, Finset.mul_sum]
  exact ⟨h.sub hs, by rw [integral_sub h hs, integral_finsetSum _ (fun i _ => hc i)]⟩

set_option maxHeartbeats 600000 in
/-- Evaluate the self pairing by compressing the character to a finite-dimensional
space containing the vector of the inverse coefficient. -/
theorem discreteSeries_character_self_integral
    (hR : R.IsInnerType) (h : R.zeroGroup = ⊤)
    (hirr : π.IsIrreducible) (ht : IsDiscreteSeries R π μ)
    (hx : x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact) (hx0 : x ≠ 0)
    (hΘ : IsRegularCharacterFunction (R := R) π 1 μ Θ)
    (hi : Integrable (fun g : R.zeroGroup => ⟪x, π.action (g : G)⁻¹ x⟫_ℂ * Θ g) μ) :
    (∫ g : R.zeroGroup, ⟪x, π.action (g : G)⁻¹ x⟫_ℂ * Θ g ∂μ) =
      diagonalSchurFactor R μ π x * (‖x‖ ^ 2 : ℝ) := by
  have := R.isInvInvariant_zeroGroup_haar hR μ
  let f (g : R.zeroGroup) := ⟪x, π.action (g : G)⁻¹ x⟫_ℂ
  have hf : Continuous f := (continuous_inner_action_right (π := π) x x).comp
    continuous_subtype_val.inv
  have h₂ : MemLp f 2 μ := (ht.2 x hx x hx).comp_measurePreserving (Measure.measurePreserving_inv μ)
  have hfin := finiteDimensional_span_translates_normalizedInverseCoefficient ht.1 hx 1
  rw [show R.normalizedInverseCoefficient π x 1 = f by ext; simp [normalizedInverseCoefficient, f]] at hfin
  let χ : R.splitComponent →* ℂˣ := 1
  have hχ (a : R.splitComponent) (z : π.Space) :
      π.action (a : G) z = (↑((χ a)⁻¹) : ℂ) • z := by
    have ha : (a : G) = 1 := R.eq_one_of_mem_zeroGroup_of_mem_splitComponent hR
      (h.symm ▸ Subgroup.mem_top _) a.property
    simp [ha, χ]
  let := hirr.1
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let := (R.zeroReductive hR).expChartedSpace
  let := (R.zeroReductive hR).lieGroup ∞
  let : T2Space G := R.t2Space
  let := R.secondCountableTopology_zeroGroup
  let := R.locallyCompactSpace_zeroGroup
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  have hχc := continuous_splitCharacter_of_action (R := R) π χ (by simpa using hχ)
  have ha := R.isAdmissible_of_isIrreducible_of_scalar hR π hirr ht.1
    (fun a => (↑((χ a)⁻¹) : ℂ)) hχ
  -- A smooth test on the zero group can be used in the distributional identity.
  have htest (F : R.zeroGroup → ℂ)
      (hs : ContMDiff 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) 𝓘(ℝ, ℂ) ∞ F)
      (hc : HasCompactSupport F) : R.extendTestFunction hR χ F ∈ TestFunction R χ := by
    apply R.extendTestFunction_mem_testFunction hR χ hχc
    exact ((R.zeroReductive hR).mem_testFunction_of_fullSlice (R.zeroGroup_zeroReductive hR)
      (R.zeroReductive_lieSplitComponent hR)).mpr ⟨hs, hc⟩
  have hext (F : R.zeroGroup → ℂ) (x : R.zeroGroup) :
      R.extendTestFunction hR χ F (x : G) = F x := congrFun (R.extendTestFunction_restrict hR χ F) x
  have hloc : LocallyIntegrable Θ μ := by
    refine locallyIntegrable_of_integrable_bump_mul (E := (R.zeroReductive hR).lieAlgebra)
      fun φ hφ hc => ?_
    have hs : ContMDiff 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) 𝓘(ℝ, ℂ) ∞
        (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.contMDiff.comp hφ
    simpa only [hext] using hΘ.2.1 _ (htest _ hs (hc.comp_left Complex.ofReal_zero))
  let j := Subgroup.inclusion R.maximalCompact_le_zeroGroup
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  obtain ⟨E, η, hE, hc, hcont, he, hfE⟩ := OrderZero.translate_space j hj hf hfin
  obtain ⟨n, v, hsum, hK, hcomp⟩ := OrderZero.common_trace_with_vector
    R.maximalCompact_le_zeroGroup μ π η hc ha x hx
  let c (i : Fin n) (g : R.zeroGroup) := ⟪v i, π.action (g : G) (v i)⟫_ℂ
  have hcc (i : Fin n) : Continuous (c i) := continuous_coefficient R π (v i) (v i)
  have hdiag (i : Fin n) : Integrable (fun g => f g * c i g) μ :=
    h₂.integrable_mul (ht.2 _ (hK i) _ (hK i))
  suffices heq : (∫ g, f g * Θ g ∂μ) = ∑ i, ∫ g, f g * c i g ∂μ by
    change (∫ g, f g * Θ g ∂μ) = _
    rw [heq]
    have hp := (discreteSeries_diagonal_pairing hR h hirr ht hx hx0).2
    calc
      _ = ∑ i, diagonalSchurFactor R μ π x * (‖⟪v i, x⟫_ℂ‖ ^ 2 : ℝ) :=
        Finset.sum_congr rfl fun i _ => hp (v i) (hK i)
      _ = _ := by rw [← Finset.mul_sum, ← Complex.ofReal_sum, hsum]
  let D (g : R.zeroGroup) := Θ g - ∑ i, c i g
  have hd : LocallyIntegrable D μ := hloc.sub
    (continuous_finsetSum _ (fun i _ => hcc i)).locallyIntegrable
  obtain ⟨hiD, hdiff⟩ := integral_trace_difference c hi hdiag
  apply sub_eq_zero.mp
  rw [← hdiff]
  apply OrderZero.pairing_zero j hj η hcont he _ hfE hiD
  apply OrderZero.continuous_pairing_zero (V := (R.zeroReductive hR).lieAlgebra) μ j η hd
  intro F hF heF x
  have htestF := htest _ (hF x).1 (hF x).2
  obtain ⟨T, -, htr, hI⟩ := hΘ.2.2 _ htestF
  have hiF := hΘ.2.1 _ htestF
  simp only [hext] at hiF htr
  have hcoeff (i : Fin n) : Integrable (fun g => F x g * c i g) μ :=
    ((hF x).1.continuous.mul (hcc i)).integrable_of_hasCompactSupport (hF x).2.mul_right
  unfold D
  rw [(integral_trace_difference c hiF hcoeff).2, ← htr]
  exact sub_eq_zero.mpr (hcomp F (fun y => ⟨(hF y).1.continuous, (hF y).2⟩) heF x T
    (fun y => by simpa only [hext] using (hI y).2))

/-- A nonzero compact-finite vector detects an equivalent discrete series by the
global character integral whenever the product is integrable. -/
theorem discreteSeries_character_integral_ne_zero_of_isEquivalent
    (hR : R.IsInnerType) (h : R.zeroGroup = ⊤)
    (hirr : π.IsIrreducible) (ht : IsDiscreteSeries R π μ)
    (hx : x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact) (hx0 : x ≠ 0)
    {σ : HilbertRepresentation.{v,w} G} (hΘ : IsRegularCharacterFunction (R := R) σ 1 μ Θ)
    (hi : Integrable (fun g : R.zeroGroup => ⟪x, π.action (g : G)⁻¹ x⟫_ℂ * Θ g) μ)
    (he : π.IsEquivalent σ) :
    (∫ g : R.zeroGroup, ⟪x, π.action (g : G)⁻¹ x⟫_ℂ * Θ g ∂μ) ≠ 0 := by
  obtain ⟨e, he⟩ := he
  have hΘ' : IsRegularCharacterFunction (R := R) π 1 μ Θ := by
    refine ⟨hΘ.1, hΘ.2.1, fun f hf => hasTraceOn_of_continuousLinearEquiv
      σ.action π.action _ _ _ _ e.symm ?_ (hΘ.2.2 f hf)⟩
    intro g y
    apply e.injective
    rw [he, e.apply_symm_apply, e.apply_symm_apply]
  rw [discreteSeries_character_self_integral hR h hirr ht hx hx0 hΘ' hi]
  exact mul_ne_zero (discreteSeries_diagonal_pairing hR h hirr ht hx hx0).1
    (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr hx0)))

end Langlands.RealReductive
