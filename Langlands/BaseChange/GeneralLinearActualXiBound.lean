import Langlands.BaseChange.GeneralLinearActualModulus
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiGlobalUpperBoundProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearSimultaneousBasisProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearCartanCoveringProof
import Langlands.BruhatTits.SpecialCompact.GeneralLinearIntegralIwasawaProof
import Langlands.GroupScheme.IntegralModel.GeneralLinearStandardPoints

/-! # The spherical function of actual `GL_N` and the minor weight -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.BaseChange.GeneralLinearActual

attribute [local instance] isAffine_G isAffineHom_G locallyOfFiniteType_G topology_G
  isTopologicalGroup_G locallyCompactSpace_G

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (N : ℕ)

local notation "iD" => GroupScheme.GeneralLinear.diagonalTorus (Fin N) (CommRingCat.of F)

/-- The decreasing cocharacter selecting the upper triangular Borel subgroup. -/
abbrev ν₀ := Aubert.General.RationalPointFamily.GL.upperCocharacter F N

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem ν₀_strictAnti :
    StrictAnti (GroupScheme.GeneralLinear.cocharacterCoordEquiv (Fin N) F (ν₀ F N)) :=
  Aubert.General.RationalPointFamily.GL.upperCocharacter_strictAnti F N

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem ν₀_generic : IsGenericCocharacter iD (ν₀ F N) :=
  Aubert.General.RationalPointFamily.GL.upperCocharacter_generic F N

/-- The integral points `GL_N(𝒪)`. -/
abbrev K₀ : Subgroup (rationalPoints (G F N)) :=
  (GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin N)).integralPoints

theorem K₀_props :
    BruhatTits.SpecialCompact.IsCompactOpenMaximal F (K₀ F N) ∧
      BruhatTits.Iwasawa.PointProductEqualities (standardParabolicPoints iD (ν₀ F N) ∅)
        (K₀ F N) :=
  BruhatTits.SpecialCompact.generalLinearIntegralIwasawa F N (ν₀ F N) (ν₀_generic F N)

theorem isCompact_K₀ : IsCompact (K₀ F N : Set (rationalPoints (G F N))) := (K₀_props F N).1.1

theorem isOpen_K₀ : IsOpen (K₀ F N : Set (rationalPoints (G F N))) := (K₀_props F N).1.2.1

theorem isIwasawaPair_K₀ :
    HarishChandraSchwartz.IsIwasawaPair (standardParabolicPoints iD (ν₀ F N) ∅) (K₀ F N) :=
  HarishChandraSchwartz.isIwasawaPair_of_pointProductEqualities (K₀_props F N).2

variable {F N}

theorem mem_K₀_iff (g : rationalPoints (G F N)) :
    g ∈ K₀ F N ↔ e F N g ∈ integralGL F N :=
  GroupScheme.GeneralLinear.mem_standardIntegralModel_integralPoints_iff ↥𝒪[F] F g

variable (F) in
theorem uniformizer_isUniformizingElement :
    Langlands.GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F)
      (SplitTorusValuation.uniformizerUnit F) := by
  let v := FML.normalizedMultiplicativeValuation F
  have hϖ0 : (SplitTorusValuation.uniformizerUnit F : F) ≠ 0 := Units.ne_zero _
  have hϖexp : v (SplitTorusValuation.uniformizerUnit F : F) = WithZero.exp (-1) := by
    have h := LocalField.ord_uniformizer F
    change FML.ord F (SplitTorusValuation.uniformizerUnit F : F) = ((1 : ℤ) : WithTop ℤ) at h
    rw [FML.ord_of_ne_zero F hϖ0, WithTop.coe_inj] at h
    change -WithZero.log (v (SplitTorusValuation.uniformizerUnit F : F)) = 1 at h
    have hlog : WithZero.log (v (SplitTorusValuation.uniformizerUnit F : F)) = -1 := by omega
    rw [← hlog, WithZero.exp_log (v.ne_zero_iff.mpr hϖ0)]
  refine ⟨?_, fun x hx => ?_⟩
  · apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).strictMono.lt_iff_lt.mp
    change v (SplitTorusValuation.uniformizerUnit F : F) < v 1
    rw [hϖexp, map_one, WithZero.exp_lt_one_iff]
    norm_num
  · refine ⟨-WithZero.log (v x), ?_⟩
    apply (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).injective
    rw [map_zpow₀]
    change v x = v (SplitTorusValuation.uniformizerUnit F : F) ^ (-WithZero.log (v x))
    rw [hϖexp, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul, mul_one, neg_neg,
      WithZero.exp_log (v.ne_zero_iff.mpr hx)]

theorem abs_uniformizer_lt_one :
    LocalField.residueNormalizedAbsoluteValue F (SplitTorusValuation.uniformizerUnit F : F) < 1 := by
  rw [SplitTorusValuation.uniformizerUnit_val, LocalField.residueNormalizedAbsoluteValue_uniformizer]
  have hq : (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  rw [zpow_neg_one]
  exact inv_lt_one_of_one_lt₀ hq

/-- The spherical function of `GL_N(F)` for `K₀` is bounded by the minor weight times a power of
`1 + σ`. -/
theorem exists_rationalXi_le (hN : 0 < N) :
    ∃ (D : ℕ) (C : ℝ), 0 < C ∧ ∀ g : rationalPoints (G F N),
      HarishChandraSchwartz.rationalXi (isCompact_K₀ F N) (isIwasawaPair_K₀ F N) g ≤
        C * minorSphericalWeight F N (e F N g) * (1 + matrixHeight F N (e F N g)) ^ D := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hG := isConnectedReductive_G F N
  have hi : IsMaximalSplitTorus (T := splitTorus.commGroupScheme (Spec (CommRingCat.of F))
      (ULift (Fin N))) iD :=
    GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin N) F
  obtain ⟨hC, -⟩ := HarishChandraSchwartz.generalLinearCartanCovering F N (ν₀ F N)
    (ν₀_strictAnti F N)
  obtain ⟨D, C, hCpos, hbound⟩ := HarishChandraSchwartz.rationalXiGlobalUpperBound F (G F N) hG
    _ iD hi (ν₀ F N) (ν₀_generic F N) (K₀ F N) (isOpen_K₀ F N) (isCompact_K₀ F N)
    (HarishChandraSchwartz.generalLinearSimultaneousBasis F N (ν₀ F N) (ν₀_generic F N)) hC
    (K₀ F N) (isOpen_K₀ F N) (isCompact_K₀ F N) (isIwasawaPair_K₀ F N) N (ρ F N)
    (isClosedSubgroup_ρ F N)
  refine ⟨D, C, hCpos, fun g => ?_⟩
  obtain ⟨lam, ⟨hlam, k₁, hk₁, k₂, hk₂, hg⟩, -⟩ := Langlands.GeneralLinear.Cartan.cartanDecomposition
    F _ (ValuativeRel.valuation F) (SplitTorusValuation.uniformizerUnit F)
    (uniformizer_isUniformizingElement F) N (e F N g)
  set t := Langlands.GeneralLinear.Iwasawa.torus (SplitTorusValuation.uniformizerUnit F) lam
  set m := (e F N).symm t
  have hk₁' : (e F N).symm k₁ ∈ K₀ F N := (mem_K₀_iff _).mpr (by simpa using hk₁)
  have hk₂' : (e F N).symm k₂ ∈ K₀ F N := (mem_K₀_iff _).mpr (by simpa using hk₂)
  have hgm : g = (e F N).symm k₁ * m * (e F N).symm k₂ := by
    apply (e F N).injective
    simp [m, hg]
  have hXi : HarishChandraSchwartz.rationalXi (isCompact_K₀ F N) (isIwasawaPair_K₀ F N) g =
      HarishChandraSchwartz.rationalXi (isCompact_K₀ F N) (isIwasawaPair_K₀ F N) m := by
    rw [hgm]
    exact HarishChandraSchwartz.rationalXi_mul_mul (isOpen_K₀ F N) (isCompact_K₀ F N)
      (isIwasawaPair_K₀ F N) hk₁' hk₂' m
  have hX : minorSphericalWeight F N (e F N g) = minorSphericalWeight F N t := by
    rw [hg, minorSphericalWeight_integral_mul_mul hk₁ hk₂]
  have hσ : matrixHeight F N (e F N g) = matrixHeight F N t := by
    rw [hg, matrixHeight_integral_mul_mul hk₁ hk₂]
  have hem : e F N m = t := by simp [m]
  have hmP : m ∈ standardParabolicPoints iD (ν₀ F N) ∅ := by
    rw [mem_standardParabolicPoints_iff (ν₀_strictAnti F N), hem]
    exact diagonalUnits_mem_finestShape_parabolic
      (F := F) (fun i => SplitTorusValuation.uniformizerUnit F ^ lam i)
  have hφ : HarishChandraSchwartz.iwasawaWeight (isIwasawaPair_K₀ F N)
      (HarishChandraSchwartz.rationalMinimalModulus iD (ν₀ F N)) m =
      NNReal.sqrt (HarishChandraSchwartz.rationalMinimalModulus iD (ν₀ F N) ⟨m, hmP⟩ : ℝ≥0) := by
    have h := HarishChandraSchwartz.iwasawaWeight_mul (hPK := isIwasawaPair_K₀ F N)
      (fun p hp => HarishChandraSchwartz.rationalMinimalModulus_eq_one iD (ν₀ F N)
        (isOpen_K₀ F N) (isCompact_K₀ F N) p hp) hmP (K₀ F N).one_mem
    rwa [mul_one] at h
  set a : Fin N → Fˣ := fun i => SplitTorusValuation.uniformizerUnit F ^ lam i
  have hc0 : 0 < LocalField.residueNormalizedAbsoluteValue F
      (SplitTorusValuation.uniformizerUnit F : F) :=
    AbsoluteValue.pos _ (Units.ne_zero _)
  have hmono : Monotone fun i => LocalField.residueNormalizedAbsoluteValue F (a i : F) := by
    intro i j hij
    simp only [a, Units.val_zpow_eq_zpow_val, map_zpow₀]
    exact zpow_le_zpow_right_of_le_one₀ hc0 abs_uniformizer_lt_one.le (hlam hij)
  have hδ : (((HarishChandraSchwartz.rationalMinimalModulus iD (ν₀ F N) ⟨m, hmP⟩ :
      ℝ≥0ˣ) : ℝ≥0) : ℝ) ≤ minorSphericalWeight F N t ^ 2 := by
    rw [rationalMinimalModulus_eq_leviModulus (ν₀_strictAnti F N)]
    have hval : ∀ p : (finestShape N).parabolic F, (p : GeneralLinear N F) =
        Langlands.GeneralLinear.Iwasawa.diagonalUnits a →
        ((((LocalFieldData.ofInstances F).leviModulus (finestShape N)
          ((finestShape N).leviProjection F p) : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
            LocalField.residueNormalizedAbsoluteValue F (a i : F) /
              LocalField.residueNormalizedAbsoluteValue F (a j : F) := by
      rintro ⟨x, hx⟩ hxa
      change x = _ at hxa
      subst hxa
      exact leviModulus_finestShape_diagonal a
    rw [hval _ hem]
    exact prod_div_le_minorSphericalWeight_sq hN a hmono
  have hXpos := minorSphericalWeight_pos (F := F) (n := N) t
  have hφle : HarishChandraSchwartz.iwasawaWeight (isIwasawaPair_K₀ F N)
      (HarishChandraSchwartz.rationalMinimalModulus iD (ν₀ F N)) m ≤
      minorSphericalWeight F N t := by
    rw [hφ, Real.coe_sqrt]
    calc Real.sqrt _ ≤ Real.sqrt (minorSphericalWeight F N t ^ 2) := Real.sqrt_le_sqrt hδ
      _ = minorSphericalWeight F N t := Real.sqrt_sq hXpos.le
  have hσm : HarishChandraSchwartz.rationalHeight (F := F) (ρ F N) m =
      matrixHeight F N (e F N g) := by
    rw [rationalHeight_ρ, hem, hσ]
  have h1 := hbound m
  rw [hσm] at h1
  rw [hXi, hX]
  calc _ ≤ _ := h1
    _ ≤ C * minorSphericalWeight F N t * (1 + matrixHeight F N (e F N g)) ^ D := by
      have hpow : 0 ≤ (1 + matrixHeight F N (e F N g)) ^ D :=
        pow_nonneg (by linarith [matrixHeight_nonneg (F := F) (e F N g)]) D
      gcongr

end Langlands.BaseChange.GeneralLinearActual
