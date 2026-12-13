import Langlands.Representation.RealReductive.MinimalPrincipalSeriesShiftProof
import Langlands.Representation.RealReductive.IwasawaHeight
import Langlands.Representation.RealReductive.BifiniteInductionObstruction
import Langlands.Representation.RealReductive.MinimalParabolicZeroLeviCompact

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Langlands.Archimedean
open scoped InnerProductSpace TensorProduct Topology ComplexConjugate

namespace Langlands.RealReductive.UnitaryCoinvariants

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w w'
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

open ParabolicPair MinimalPrincipalSeriesData

private theorem dagger_split (H : P.splitPart) :
    R.dagger (R.toUnits (P.splitPartExp H : G) : 𝔸) =
      (R.toUnits (P.splitPartExp H : G) : 𝔸) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have := moduleNormedRing_completeSpace 𝔸
  rw [P.coe_splitPartExp, R.coe_toUnits_exp, involution_apply_exp R.dagger (H : 𝔸)]
  change NormedSpace.exp (R.dagger (H : 𝔸)) = NormedSpace.exp (H : 𝔸)
  rw [P.dagger_eq _ H.2]

private theorem split_left (H : P.splitPart) (x : G) :
    P.nilradicalCoeffDet ((P.splitPartExp H : G)⁻¹ * x) =
      P.nilradicalCoeffDet (x * (P.splitPartExp (-H) : G)) := by
  let s : P.inducingSubgroup := ⟨P.splitPartExp (-H),
    P.leviSubgroup_le_inducingSubgroup (P.splitPartExp (-H)).2⟩
  have hd : ∀ a : 𝔸, R.ad (P.splitPartExp H) (R.dagger a) = R.dagger (R.ad s a) := by
    intro a
    have hs : (s : G) = (P.splitPartExp H : G)⁻¹ := by
      change (P.splitPartExp (-H) : G) = _
      rw [P.splitPartExp_neg, Subgroup.coe_inv]
    have h := dagger_split (-H)
    rw [P.splitPartExp_neg, Subgroup.coe_inv, map_inv] at h
    rw [hs, R.ad_apply, R.ad_apply, map_inv, inv_inv, R.dagger.apply_mul,
      R.dagger.apply_mul, dagger_split, h, mul_assoc]
  have hm : P.nilradicalCoeffMatrix ((P.splitPartExp H : G)⁻¹ * x) =
      P.nilradicalCoeffMatrix x * Complex.ofRealHom.mapMatrix (LinearMap.toMatrix
        P.nilradicalBasis P.nilradicalBasis (P.nilradicalAd s)) := by
    ext i j
    simp only [nilradicalCoeffMatrix, Matrix.mul_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe]
    rw [R.adCoeff_inv_mul, hd, P.ad_nilradicalBasis]
    simp only [map_sum, map_smul]
    rw [R.adCoeff_sum_smul_right]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [P.nilradicalCoeffDet_mul x s, nilradicalCoeffDet, hm, Matrix.det_mul,
    ← RingHom.map_det, LinearMap.det_toMatrix, Complex.ofRealHom_eq_coe, nilradicalDet_apply,
    nilradicalCoeffDet, mul_comm]

private theorem det_real (x : G) : conj (P.nilradicalCoeffDet x) = P.nilradicalCoeffDet x := by
  let B : Matrix (Fin (Module.finrank ℝ P.nilradical)) (Fin (Module.finrank ℝ P.nilradical)) ℝ :=
    fun i j => traceForm (R.ad x (P.nilradicalBasis i)) (R.dagger (P.nilradicalBasis j))
  have hC : P.nilradicalCoeffMatrix x = Complex.ofRealHom.mapMatrix B := rfl
  rw [nilradicalCoeffDet, hC, ← RingHom.map_det, Complex.ofRealHom_eq_coe, Complex.conj_ofReal]

variable (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)

set_option maxHeartbeats 800000 in
private theorem mul_mem [FiniteDimensional ℂ σ.Space] (ν ν' μ : P.ComplexDual)
    {E : Submodule ℂ (G → ℂ)} [FiniteDimensional ℂ E] (hE : IsTranslationSpace E)
    (hcov : ∀ f ∈ E, P.IsRightCovariant μ f) (f : E)
    (F : P.normalizedInductionSpace σ ν')
    (hF : F ∈ harishChandraSpace R (P.normalizedInduction σ ν').toFrechet) :
    inductionMul σ ν ν' (restrictInvariant μ hE hcov f) F ∈
      harishChandraSpace R (P.normalizedInduction σ ν).toFrechet := by
  let T := restrictInvariant μ hE hcov
  have hFK := (mem_kFiniteVectors_iff _ _ _).1 hF.1
  have hK : inductionMul σ ν ν' (T f) F ∈ kFiniteVectors
      (P.normalizedInduction σ ν).toFrechet.linearRepresentation R.maximalCompact := by
    refine (mem_kFiniteVectors_iff (W := (P.normalizedInduction σ ν).Space) _ _ _).2 ?_
    have := LinearMap.finiteDimensional_range T
    have hFK' : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
        P.normalizedInductionRep σ ν' (k : G) F)) := hFK
    have h := finiteDimensional_span_of_forall_eq_apply
      ((ContinuousLinearMap.coeLM ℂ) ∘ₗ inductionMul σ ν ν') (LinearMap.range T)
      (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
        P.normalizedInductionRep σ ν' (k : G) F))
      (Set.range fun k : R.maximalCompact =>
        P.normalizedInductionRep σ ν (k : G) (inductionMul σ ν ν' (T f) F)) (by
        rintro _ ⟨k, rfl⟩
        refine ⟨T (hE.op k f), LinearMap.mem_range_self _ _,
          P.normalizedInductionRep σ ν' (k : G) F, Submodule.subset_span ⟨k, rfl⟩, ?_⟩
        change _ = P.normalizedInductionRep σ ν (k : G) (inductionMul σ ν ν' (T f) F)
        rw [normalizedInductionRep_compact_inductionMul]
        rfl)
    exact h
  exact ⟨hK, kFiniteVectors_le_smoothVectorsFrechet R _
    (P.isAdmissibleLC_normalizedInductionRep σ ν) hK⟩

private theorem mul_inner (ν ν' : P.ComplexDual) (h : P.compactInvariant)
    (hr : ∀ k, conj ((h : C(R.maximalCompact, ℂ)) k) = (h : C(R.maximalCompact, ℂ)) k)
    (a : P.normalizedInductionSpace σ ν) (y : P.normalizedInductionSpace σ ν') :
    ⟪a, inductionMul σ ν ν' h y⟫_ℂ = ⟪inductionMul σ ν' ν h a, y⟫_ℂ := by
  let f : C(R.maximalCompact, ℂ) := h
  change ⟪a.val, compactMul σ f y.val⟫_ℂ = ⟪compactMul σ f a.val, y.val⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_compactMul (σ := σ) f a.val, coeFn_compactMul (σ := σ) f y.val] with k ha hy
  change ⟪a.val k, compactMul σ f y.val k⟫_ℂ = ⟪compactMul σ f a.val k, y.val k⟫_ℂ
  rw [ha, hy, inner_smul_left, inner_smul_right, show conj (f k) = f k from hr k]

set_option maxHeartbeats 1000000 in
/-- A real compact multiplier nonvanishing at the identity which converts
coefficients on `AM` to ones at a strictly positive parameter. -/
theorem shift_exists [FiniteDimensional ℂ σ.Space] (hP : P.IsMinimal) (ν : P.ComplexDual) :
    ∃ (μ : P.ComplexDual) (h : P.compactInvariant), ν + μ ∈ P.positiveConeTranslate 0 ∧
      (h : C(R.maximalCompact, ℂ)) 1 ≠ 0 ∧
      (∀ (τ τ' : P.ComplexDual) (F : P.normalizedInductionSpace σ τ'),
        F ∈ harishChandraSpace R (P.normalizedInduction σ τ').toFrechet →
        inductionMul σ τ τ' h F ∈ harishChandraSpace R (P.normalizedInduction σ τ).toFrechet) ∧
      ∀ (H : P.splitPart) (m : P.zeroLeviSubgroup) (a : P.normalizedInductionSpace σ ν)
        (y : P.normalizedInductionSpace σ (ν + μ)),
        let g := (P.splitPartExp H : G) * (m : G)
        ⟪a, P.normalizedInductionRep σ ν g (inductionMul σ ν (ν + μ) h y)⟫_ℂ =
          Complex.exp (-μ H) * ⟪inductionMul σ (ν + μ) ν h a,
            P.normalizedInductionRep σ (ν + μ) g y⟫_ℂ := by
  obtain ⟨j, hj⟩ := P.exists_add_ofReal_rho_sub_mem_positiveConeTranslate hP
    (ν + ComplexDual.ofReal (P := P) P.rho)
  let μ : P.ComplexDual := ComplexDual.ofReal (P := P) (((4 * j : ℕ) : ℝ) • P.rho)
  let E := P.nilradicalCoeffSpace j
  have hE : IsTranslationSpace E := P.isTranslationSpace_nilradicalCoeffSpace j
  have hcov : ∀ f ∈ E, P.IsRightCovariant μ f :=
    fun _ hf => P.isRightCovariant_of_mem_nilradicalCoeffSpace hf
  let f : G → ℂ := P.nilradicalCoeffDet ^ (2 * j)
  have hf : f ∈ E := by
    simpa only [funLeftTranslate_one] using P.funLeftTranslate_mem_nilradicalCoeffSpace j 1
  let h := restrictInvariant μ hE hcov ⟨f, hf⟩
  refine ⟨μ, h, ?_, ?_, fun τ τ' => mul_mem σ τ τ' μ hE hcov ⟨f,hf⟩, ?_⟩
  · rwa [show ν + μ = ν + ComplexDual.ofReal (P := P) P.rho + μ -
      ComplexDual.ofReal (P := P) P.rho by abel]
  · exact pow_ne_zero _ P.nilradicalCoeffDet_one_ne_zero
  intro H m a y g
  have hh : ∀ k : R.maximalCompact, ((Complex.exp (-μ H) • h : P.compactInvariant) :
      C(R.maximalCompact, ℂ)) k = f (g⁻¹ * k) := by
    intro k
    change Complex.exp (-μ H) * f k = f (((P.splitPartExp H : G) * (m : G))⁻¹ * k)
    rw [mul_inv_rev, mul_assoc]
    have he := P.funLeftTranslate_nilradicalCoeffDet_pow j
      ⟨m, P.leviSubgroup_le_inducingSubgroup m.2.1⟩
      (P.mem_maximalCompact_of_mem_zeroLeviSubgroup hP m.2) m.2
    rw [show f ((m : G)⁻¹ * ((P.splitPartExp H : G)⁻¹ * k)) =
        f ((P.splitPartExp H : G)⁻¹ * k) from congrFun he _]
    have hs : f ((P.splitPartExp H : G)⁻¹ * k) = f (k * (P.splitPartExp (-H) : G)) :=
      congrArg (· ^ (2 * j)) (split_left H k)
    rw [hs, hcov f hf k ⟨P.splitPartExp (-H),
      P.leviSubgroup_le_inducingSubgroup (P.splitPartExp (-H)).2⟩,
      P.splitCoord_inducingLevi_splitPartExp, map_neg]
  rw [normalizedInductionRep_inductionMul (σ := σ) ν μ (hcov f hf) g h _ (fun _ => rfl) hh,
    map_smul, smul_apply, inner_smul_right, mul_inner σ ν (ν + μ) h]
  intro k
  change conj (P.nilradicalCoeffDet k ^ (2 * j)) = P.nilradicalCoeffDet k ^ (2 * j)
  rw [map_pow, det_real]

end Langlands.RealReductive.UnitaryCoinvariants
