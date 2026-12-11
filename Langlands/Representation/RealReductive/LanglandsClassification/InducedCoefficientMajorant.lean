import Langlands.Representation.RealReductive.AdjointTorusCentralizerProof
import Langlands.Representation.RealReductive.Bridge.ZeroLeviInnerType
import Langlands.Representation.RealReductive.InductionContinuousComparison
import Langlands.Representation.RealReductive.InductionUnitarity
import Langlands.Representation.RealReductive.LanglandsClassification.StandardLeviIwasawa
import Langlands.Representation.RealReductive.LeviInnerType
import Langlands.Representation.RealReductive.TemperedLpXiProof
import Langlands.Representation.RealReductive.UnitaryAdmissibility
import Langlands.Representation.RealReductive.ZeroLeviZeroGroupProof

/-! # A spherical integral majorant for compact-finite induced coefficients -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Archimedean
open scoped InnerProductSpace

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

local notation "K" => R.maximalCompact
local notation "J" => P.zeroLevi.maximalCompact
local notation "μK" => R.maximalCompactHaar
local notation "μJ" => P.zeroLevi.maximalCompactHaar
local notation "π" => P.normalizedInduction σ ν
local notation "HC" => harishChandraSpace R (HilbertRepresentation.toFrechet π)
local notation "F" => P.continuousInductionRepresentative σ ν

private def compactValueSpan (x : HC) : Submodule ℂ σ.Space :=
  Submodule.span ℂ (Set.range fun k : K => F x (k : G))

private theorem mem_compactValueSpan (x : HC) (k : K) :
    F x (k : G) ∈ compactValueSpan P σ ν x :=
  Submodule.subset_span ⟨k, rfl⟩

private theorem finiteDimensional_compactValueSpan (x : HC) :
    FiniteDimensional ℂ (compactValueSpan P σ ν x) := by
  let V := Submodule.span ℂ (Set.range fun k : K => (π).action (k : G) x.val)
  have : FiniteDimensional ℂ V := HarishChandraSpace.kFinite x.property
  have hV : V ≤ HC := Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩
    exact HarishChandraSpace.action_mem k x.property)
  let W := V.comap (harishChandraSpace R (π).toFrechet).subtype
  have : FiniteDimensional ℂ W := (Submodule.comapSubtypeEquivOfLe hV).symm.finiteDimensional
  let E : HC →ₗ[ℂ] σ.Space :=
    { toFun := fun z => F z 1
      map_add' := fun z z' => by rw [map_add, ContinuousMap.add_apply]
      map_smul' := fun c z => by rw [map_smul, ContinuousMap.smul_apply, RingHom.id_apply] }
  have hle : compactValueSpan P σ ν x ≤ W.map E := Submodule.span_le.mpr (by
    rintro _ ⟨k, rfl⟩
    refine Submodule.mem_map.mpr ⟨harishChandraKAction R (π).toFrechet k⁻¹ x,
      Submodule.subset_span ⟨k⁻¹, rfl⟩, ?_⟩
    change F (harishChandraKAction R (π).toFrechet k⁻¹ x) 1 = F x (k : G)
    rw [P.continuousInductionRepresentative_kAction]
    simp)
  exact Submodule.finiteDimensional_of_le hle

private def compactZeroLeviInclusion : J →* K where
  toFun j := ⟨(j : P.zeroLeviSubgroup), by
    change (j : P.zeroLeviSubgroup) ∈ R.maximalCompact.subgroupOf P.zeroLeviSubgroup
    exact P.zeroLevi_maximalCompact ▸ j.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem continuous_compactZeroLeviInclusion : Continuous (compactZeroLeviInclusion P) :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem continuousInductionRepresentative_mul_zeroLevi (x : HC)
    (g : G) (m : P.zeroLeviSubgroup) :
    F x (g * (m : G)) = σ.action m⁻¹ (F x g) := by
  have hs : (m : G) ∈ P.inducingSubgroup := P.leviSubgroup_le_inducingSubgroup m.property.1
  rw [P.continuousInductionRepresentative_mul σ ν x g ⟨m, hs⟩]
  have he := P.inducingRep_inv_mul_exp_mul σ ν m.property
    (0 : P.splitPart) (P.nilradicalSubgroup.one_mem)
  rw [map_zero, map_zero, Complex.ofReal_zero, add_zero, neg_zero, Complex.exp_zero, one_smul] at he
  simpa only [← P.coe_splitPartExp, P.splitPartExp_zero, Subgroup.coe_one, mul_one] using
    congrArg (fun T : σ.Space →L[ℂ] σ.Space => T (F x g)) he

private theorem compactValueSpan_le_kFiniteVectors (x : HC) :
    compactValueSpan P σ ν x ≤ kFiniteVectors (linearRepresentation σ.action) J := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, rfl⟩
  apply (mem_kFiniteVectors_iff (linearRepresentation σ.action) J (F x (k : G))).mpr
  have := finiteDimensional_compactValueSpan P σ ν x
  apply Submodule.finiteDimensional_of_le (S₂ := compactValueSpan P σ ν x)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  have h := continuousInductionRepresentative_mul_zeroLevi P σ ν x (k : G)
    ((j : P.zeroLeviSubgroup)⁻¹)
  rw [inv_inv] at h
  change σ.action (j : P.zeroLeviSubgroup) (F x (k : G)) ∈ compactValueSpan P σ ν x
  rw [← h]
  exact mem_compactValueSpan P σ ν x (k * compactZeroLeviInclusion P j⁻¹)

private theorem induction_coefficient_integral (x y : HC) (h : G) :
    @inner ℂ (π).Space _ y.val ((π).action h x.val) =
      ∫ k : K, ⟪F y (k : G), F x (h⁻¹ * k)⟫_ℂ ∂μK := by
  have hy := P.toLp_continuousInductionRepresentative σ ν y
  have hx := P.toLp_continuousCompactTranslate σ ν (F x)
    (P.continuousInductionRepresentative_mul σ ν x) x.val
    (P.toLp_continuousInductionRepresentative σ ν x) h
  change ⟪y.val.val, (P.normalizedInductionRep σ ν h x.val).val⟫_ℂ = _
  rw [← hy, ← hx, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := μK) (𝕜 := ℂ)
      (P.continuousCompactTranslate σ (F y) 1),
    ContinuousMap.coeFn_toLp (p := 2) (μ := μK) (𝕜 := ℂ)
      (P.continuousCompactTranslate σ (F x) h)] with k hky hkx
  rw [hky, hkx]
  simp only [continuousCompactTranslate, ContinuousMap.coe_mk, inv_one, one_mul]

variable {P₀ : ParabolicPair R} (hStd : P.IsStandardIn P₀) (hmin : P₀.IsMinimal)

local notation "Q" => P₀.zeroLeviMinimalPair P hmin (And.left hStd)
local notation "hQ" => P₀.zeroLeviMinimalPair_isMinimal P hmin (And.left hStd)
local notation "d" => P₀.minimalIwasawaCoordinates hmin
local notation "dM" => minimalIwasawaCoordinates Q hQ

private theorem zeroLevi_isTemperedXi (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ) : IsTemperedXi P.zeroLevi σ dM := by
  let : MeasurableSpace P.zeroLevi.zeroGroup := borel _
  let : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
  obtain ⟨hirr, μ, hμ, ht⟩ := hσ
  have hz : P.zeroLevi.zeroGroup = ⊤ := zeroLeviZeroGroup 𝔸 G R P
  have hu : σ.IsUnitary := fun g x y =>
    ht.1 ⟨g, hz ▸ Subgroup.mem_top g⟩ x y
  have hinner := P.zeroLevi_isInnerType
    (P.leviGroup_isInnerType adjointTorusCentralizerStatement hR)
  exact (temperedLpXi 𝔸 P.zeroLeviSubgroup P.zeroLevi hinner μ hμ dM σ hirr
    (P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hirr hu)).mp ht

private theorem compactValues_coefficient_bound
    (hΞ : IsTemperedXi P.zeroLevi σ dM) (x y : HC) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k l : K) (m : P.zeroLeviSubgroup),
      ‖⟪F y (k : G), σ.action m (F x (l : G))⟫_ℂ‖ ≤
        C * RealReductiveGroup.sphericalXi dM m := by
  let V := compactValueSpan P σ ν y
  let W := compactValueSpan P σ ν x
  have : FiniteDimensional ℂ V := finiteDimensional_compactValueSpan P σ ν y
  have : FiniteDimensional ℂ W := finiteDimensional_compactValueSpan P σ ν x
  let b := stdOrthonormalBasis ℂ V
  let c := stdOrthonormalBasis ℂ W
  have hz : P.zeroLevi.zeroGroup = ⊤ := zeroLeviZeroGroup 𝔸 G R P
  have hb (i : Fin (Module.finrank ℂ V)) (j : Fin (Module.finrank ℂ W)) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ m : P.zeroLeviSubgroup,
        ‖⟪(b i : σ.Space), σ.action m (c j : σ.Space)⟫_ℂ‖ ≤
          C * RealReductiveGroup.sphericalXi dM m := by
    obtain ⟨C, hC, hbound⟩ := hΞ.exists_nonneg_norm_coefficient_le
      (compactValueSpan_le_kFiniteVectors P σ ν y (b i).property)
      (compactValueSpan_le_kFiniteVectors P σ ν x (c j).property)
    exact ⟨C, hC, fun m => hbound ⟨m, hz ▸ Subgroup.mem_top m⟩⟩
  choose C hC hbound using hb
  let fy := P.continuousCompactTranslate σ (F y) 1
  let fx := P.continuousCompactTranslate σ (F x) 1
  have hnonneg : 0 ≤ ∑ i, ∑ j, C i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC i j
  refine ⟨‖fy‖ * ‖fx‖ * (∑ i, ∑ j, C i j),
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hnonneg, ?_⟩
  intro k l m
  let v : V := ⟨F y (k : G), mem_compactValueSpan P σ ν y k⟩
  let w : W := ⟨F x (l : G), mem_compactValueSpan P σ ν x l⟩
  have hv : ‖v‖ ≤ ‖fy‖ := by
    change ‖F y (k : G)‖ ≤ ‖fy‖
    simpa only [fy, continuousCompactTranslate,
      ContinuousMap.coe_mk, inv_one, one_mul] using fy.norm_coe_le_norm k
  have hw : ‖w‖ ≤ ‖fx‖ := by
    change ‖F x (l : G)‖ ≤ ‖fx‖
    simpa only [fx, continuousCompactTranslate,
      ContinuousMap.coe_mk, inv_one, one_mul] using fx.norm_coe_le_norm l
  have hb' (i : Fin (Module.finrank ℂ V)) : ‖b.repr v i‖ ≤ ‖fy‖ := by
    rw [b.repr_apply_apply]
    exact (norm_inner_le_norm (b i) v).trans (by simpa only
      [b.orthonormal.norm_eq_one, one_mul] using hv)
  have hc' (j : Fin (Module.finrank ℂ W)) : ‖c.repr w j‖ ≤ ‖fx‖ := by
    rw [c.repr_apply_apply]
    exact (norm_inner_le_norm (c j) w).trans (by simpa only
      [c.orthonormal.norm_eq_one, one_mul] using hw)
  have he (v' : V) (w' : W) :
      ⟪(v' : σ.Space), σ.action m (w' : σ.Space)⟫_ℂ =
        ∑ i, ∑ j, starRingEnd ℂ (b.repr v' i) * c.repr w' j *
          ⟪(b i : σ.Space), σ.action m (c j : σ.Space)⟫_ℂ := by
    conv_lhs => rw [← b.sum_repr v', ← c.sum_repr w']
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, sum_inner,
      inner_sum, map_sum, map_smul, inner_smul_left, inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  change ‖⟪(v : σ.Space), σ.action m (w : σ.Space)⟫_ℂ‖ ≤ _
  rw [he]
  calc
    _ ≤ ∑ i, ∑ j, ‖starRingEnd ℂ (b.repr v i) * c.repr w j *
          ⟪(b i : σ.Space), σ.action m (c j : σ.Space)⟫_ℂ‖ := by
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, ‖fy‖ * ‖fx‖ * (C i j * RealReductiveGroup.sphericalXi dM m) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_conj]
      gcongr
      · exact hb' i
      · exact hc' j
      · exact hbound i j m
    _ = _ := by simp only [← mul_assoc, ← Finset.sum_mul, ← Finset.mul_sum]

private theorem parameterWeight_standard (a : P.splitPart)
    (ha : ∀ X : P.splitPart, traceForm (a : 𝔸) (X : 𝔸) = (ν X).re)
    (m : P.zeroLeviSubgroup) (X : P.splitPart) (n : P.nilradicalSubgroup) (k : K) :
    (d).parameterWeight a ((m : G) * P.splitPartExp X * n * k) =
      Real.exp (P.rho X + (ν X).re) * (dM).iwasawaWeight m := by
  let L := ((Q).minimalIwasawaSplitEquiv hQ).symm ((dM).projection m)
  let T : P₀.splitPart := Submodule.inclusion hStd.1 X + ⟨L, L.property.1⟩
  have hp : (d).projection ((m : G) * P.splitPartExp X * n * k) =
      P₀.minimalIwasawaSplitEquiv hmin T := standard_iwasawa_projection hStd hmin m X n k
  have hOrth := P.involutionTraceForm_sub_splitProj (L : 𝔸) a.property
  rw [LinearMap.mem_ker.mp L.property.2, sub_zero, involutionTraceForm_comm,
    P.involutionTraceForm_of_split _ a.property, traceForm_comm (L : 𝔸)] at hOrth
  have hTrace : traceForm (a : 𝔸) (T : 𝔸) = (ν X).re := by
    change traceForm (a : 𝔸) ((X : 𝔸) + L) = _
    rw [traceForm_add_right, ha]
    linarith
  have hRho : (Q).rho L = (dM).rho ((dM).projection m) := by
    rw [← (Q).minimalIwasawa_rho hQ L]
    exact congrArg (dM).rho (((Q).minimalIwasawaSplitEquiv hQ).apply_symm_apply _)
  rw [RealReductiveGroup.IwasawaCoordinates.parameterWeight, hp, P₀.minimalIwasawa_rho,
    standard_rho_add hStd hmin, hRho]
  change Real.exp (P.rho X + (dM).rho ((dM).projection m) + traceForm (a : 𝔸) (T : 𝔸)) = _
  rw [hTrace, add_right_comm, Real.exp_add, RealReductiveGroup.IwasawaCoordinates.iwasawaWeight]

private theorem compact_pointwise_average_bound (a : P.splitPart)
    (ha : ∀ X : P.splitPart, traceForm (a : 𝔸) (X : 𝔸) = (ν X).re)
    (x y : HC) (C : ℝ)
    (hC : ∀ (k l : K) (m : P.zeroLeviSubgroup),
      ‖⟪F y (k : G), σ.action m (F x (l : G))⟫_ℂ‖ ≤ C * RealReductiveGroup.sphericalXi dM m)
    (h : G) (k : K) :
    ‖⟪F y (k : G), F x (h⁻¹ * k)⟫_ℂ‖ ≤
      C * ∫ j : J, (d).parameterWeight a ((compactZeroLeviInclusion P j : G) * ((k : G)⁻¹ * h))
        ∂μJ := by
  obtain ⟨l, hl, m, hm, X, n, hn, hL⟩ := P.exists_eq_mul_mul_mul (h⁻¹ * (k : G))
  let l₀ : K := ⟨l, hl⟩
  let m₀ : P.zeroLeviSubgroup := ⟨m, hm⟩
  let n₀ : P.nilradicalSubgroup := ⟨n, hn⟩
  let s : P.inducingSubgroup := ⟨_, P.mul_exp_mul_mem_inducingSubgroup hm X hn⟩
  have hsv : h⁻¹ * (k : G) = (l₀ : G) * s := by
    rw [← hL]
    simp only [s, l₀, mul_assoc]
  have hnorm :
      ‖⟪F y (k : G), F x (h⁻¹ * k)⟫_ℂ‖ =
        Real.exp (P.rho (-X) + (ν (-X)).re) * ‖⟪F y (k : G), σ.action m₀⁻¹ (F x (l₀ : G))⟫_ℂ‖ := by
    rw [hsv, P.continuousInductionRepresentative_mul σ ν x l₀ s]
    rw [show P.inducingRep σ ν s⁻¹ =
        Complex.exp (-(ν X + (P.rho X : ℂ))) • σ.action m₀⁻¹ from
      P.inducingRep_inv_mul_exp_mul σ ν hm X hn,
      smul_apply, inner_smul_right, norm_mul, Complex.norm_exp]
    congr 2
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, map_neg]
    ring
  have hinv : (k : G)⁻¹ * h = (n₀ : G)⁻¹ *
      (((P.splitPartExp X : G)⁻¹ * (m₀ : G)⁻¹) * (l₀ : G)⁻¹) := by
    simpa only [s, mul_inv_rev, inv_inv, ← P.coe_splitPartExp, mul_assoc] using
      congrArg (fun z : G => z⁻¹) hsv
  have hcomm : (P.splitPartExp X : G)⁻¹ * (m₀ : G)⁻¹ =
      (m₀ : G)⁻¹ * (P.splitPartExp (-X) : G) := by
    rw [P.splitPartExp_neg, Subgroup.coe_inv]
    exact congrArg (fun z : P.leviSubgroup => (z : G))
      ((P.commute_splitPartExp ⟨m, hm.1⟩ X).inv_inv.eq).symm
  have hweight (j : J) :
      (d).parameterWeight a ((compactZeroLeviInclusion P j : G) * ((k : G)⁻¹ * h)) =
        Real.exp (P.rho (-X) + (ν (-X)).re) * (dM).iwasawaWeight ((j : P.zeroLeviSubgroup) * m₀⁻¹) := by
    let j₀ : P.leviSubgroup := ⟨(j : P.zeroLeviSubgroup), (j : P.zeroLeviSubgroup).property.1⟩
    let n' := P.nilradicalLeviConj j₀ n₀⁻¹
    have hn' := nilradicalSubgroup_le_of_standard hStd n'.property
    let m' : P.zeroLeviSubgroup := (j : P.zeroLeviSubgroup) * m₀⁻¹
    let g₀ := (m' : G) * P.splitPartExp (-X) * (1 : P.nilradicalSubgroup) * l₀⁻¹
    have hprod : (compactZeroLeviInclusion P j : G) * ((k : G)⁻¹ * h) = (n' : G) * g₀ := by
      rw [hinv, hcomm]
      change (j₀ : G) * _ = (n' : G) * g₀
      simp only [g₀, m', n', P.coe_nilradicalLeviConj, Subgroup.coe_mul, Subgroup.coe_one,
        Subgroup.coe_inv, mul_one]
      change (j₀ : G) * _ =
        ((j₀ : G) * (n₀ : G)⁻¹ * (j₀ : G)⁻¹) *
          (((j₀ : G) * (m₀ : G)⁻¹) * P.splitPartExp (-X) * (l₀ : G)⁻¹)
      group
    have hp : (d).projection ((n' : G) * g₀) = (d).projection g₀ :=
      minimalIwasawa_projection_nilradical_mul hmin ⟨n', hn'⟩ g₀
    rw [hprod]
    calc
      _ = (d).parameterWeight a g₀ := by
        simp only [RealReductiveGroup.IwasawaCoordinates.parameterWeight, hp]
      _ = _ := parameterWeight_standard P ν hStd hmin a ha m' (-X) 1 l₀⁻¹
  simp_rw [hweight]
  have hXiEq : (∫ j : J, (dM).iwasawaWeight ((j : P.zeroLeviSubgroup) * m₀⁻¹) ∂μJ) =
      RealReductiveGroup.sphericalXi dM m₀⁻¹ :=
    (RealReductiveGroup.sphericalXi_eq_integral_iwasawaWeight dM m₀⁻¹).symm
  rw [integral_const_mul, hnorm, hXiEq]
  calc
    _ ≤ Real.exp (P.rho (-X) + (ν (-X)).re) *
        (C * RealReductiveGroup.sphericalXi dM m₀⁻¹) :=
      mul_le_mul_of_nonneg_left (hC k l₀ m₀⁻¹) (Real.exp_pos _).le
    _ = _ := by ring

/-- The norm of a compact-finite normalized induced coefficient is bounded
by the integral of the minimal Iwasawa weight with the real inducing parameter. -/
theorem inducedCoefficient_majorant (hStandard : P.IsStandardIn P₀) (hR : R.IsInnerType)
    (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
    (a : P.splitPart) (ha : ∀ X : P.splitPart, traceForm (a : 𝔸) (X : 𝔸) = (ν X).re)
    (x y : HC) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : G,
      ‖@inner ℂ (π).Space _ y.val ((π).action h x.val)‖ ≤
        C * ∫ k : K, (d).parameterWeight a ((k : G) * h) ∂μK := by
  obtain ⟨C, hC₀, hC⟩ := compactValues_coefficient_bound P σ ν hStandard hmin
    (zeroLevi_isTemperedXi P σ hStandard hmin hR hσ) x y
  refine ⟨C, hC₀, fun h => ?_⟩
  let B (k : K) (j : J) :=
    (d).parameterWeight a ((compactZeroLeviInclusion P j : G) * ((k : G)⁻¹ * h))
  have hB : Continuous (Function.uncurry B) := by
    exact ((d).continuous_parameterWeight a).comp
      ((continuous_subtype_val.comp ((continuous_compactZeroLeviInclusion P).comp continuous_snd)).mul
        ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_const))
  have hBi : Integrable (Function.uncurry B) ((μK).prod μJ) :=
    hB.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let coeff (k : K) := ⟪F y (k : G), F x (h⁻¹ * k)⟫_ℂ
  have hcoeff : Continuous coeff := (F y).continuous.comp continuous_subtype_val |>.inner
    ((F x).continuous.comp (continuous_const.mul continuous_subtype_val))
  have hInt : (∫ k : K, ∫ j : J, B k j ∂μJ ∂μK) =
      ∫ k : K, (d).parameterWeight a ((k : G) * h) ∂μK := by
    have := R.isInvInvariant_maximalCompactHaar
    rw [integral_integral_swap hBi]
    have hJ (j : J) : (∫ k : K, B k j ∂μK) = ∫ k : K, (d).parameterWeight a ((k : G) * h) ∂μK := by
      let f (k : K) := (d).parameterWeight a ((compactZeroLeviInclusion P j : G) * ((k : G) * h))
      calc
        _ = ∫ k : K, f k ∂μK := integral_inv_eq_self f μK
        _ = _ := by
          simpa only [f, Subgroup.coe_mul, mul_assoc] using
            integral_mul_left_eq_self (μ := μK)
              (fun k : K => (d).parameterWeight a ((k : G) * h)) (compactZeroLeviInclusion P j)
    simp_rw [hJ]
    simp
  rw [induction_coefficient_integral]
  change ‖∫ k : K, coeff k ∂μK‖ ≤ _
  calc
    _ ≤ ∫ k : K, ‖coeff k‖ ∂μK := norm_integral_le_integral_norm _
    _ ≤ ∫ k : K, C * (∫ j : J, B k j ∂μJ) ∂μK := by
      apply integral_mono
      · exact hcoeff.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · exact hBi.integral_prod_left.const_mul C
      · exact compact_pointwise_average_bound P σ ν hStandard hmin a ha x y C hC h
    _ = _ := by rw [integral_const_mul, hInt]

end Langlands.RealReductive.ParabolicPair
