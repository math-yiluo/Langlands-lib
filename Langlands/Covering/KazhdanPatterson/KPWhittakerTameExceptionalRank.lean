import Langlands.Covering.KazhdanPatterson.KPWhittakerTameUpperBound
import Langlands.Covering.KazhdanPatterson.KPWhittakerTameLowerBound

/-! # The rank of the long intertwiner on a tame exceptional principal series -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation permutationInversionCount simpleReflection)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open scoped ValuativeRel

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The uniformizer `ϖ` as a unit. -/
local notation "ϖ₀" => Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)

variable {r n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

omit [NeZero n] in
/-- An exceptional central character satisfies the root condition for every permutation: its root
power character at `(a, b)` is `|·|^{b-a}` (`kpRootPowerCharacter_exceptional`). -/
theorem kpTameRootCondition_of_exceptional (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {ω : Subgroup.center (leviPreimage (BlockShape.singletons (r + 1)) σ) →* ℂˣ}
    (hω : IsKPExceptionalCharacter σ H c hA hσ ω) (w : Equiv.Perm (Fin (r + 1))) :
    KPTameRootCondition σ H c hA hσ ω w := by
  intro a b hab _
  have hπ : FML.ord F ((ϖ₀ : Fˣ) : F) = 1 := LocalField.ord_uniformizer F
  rw [kpRootPowerCharacter_exceptional σ H c hA hσ ω hω a b]
  refine ⟨fun y hy => ?_, ?_⟩
  · rw [MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, kpAbsoluteValueCharacter_apply, hy,
      Complex.ofReal_one, one_zpow]
  · rw [MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, kpAbsoluteValueCharacter_apply,
      LocalField.residueNormalizedAbsoluteValue_of_ord_one F hπ, norm_zpow, Complex.norm_real,
      Real.norm_eq_abs]
    have hq1 : (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
      exact_mod_cast LocalField.residueCardinality_gt_one F
    have hpos : (0 : ℝ) < (LocalField.residueCardinality F : ℝ)⁻¹ := by positivity
    rw [abs_of_pos hpos]
    have hk : (0 : ℤ) < (b.val : ℤ) - a.val := by
      have : a.val < b.val := hab
      omega
    exact zpow_lt_one₀ hpos (inv_lt_one_of_one_lt₀ hq1) hk

variable (hn : (n : F) ≠ 0) (ψ : UnitaryAdditiveCharacter F)

set_option maxHeartbeats 8000000 in
omit [NeZero n] in
/-- **Factorization through a first simple step.** If `s_i` is a descent of `w` and the root
condition holds for `w`, the range of the transpose of the standard intertwiner for `w` lies in the
range of the transpose of the standard simple intertwiner for `s_i` at `P`: the intertwiner for
`w = (w s_i) s_i` is the composite of the simple one and the one for `w s_i`
(`hasKPIntertwiningIntegral_comp_succ`). -/
theorem range_kpWhittakerTranspose_le_simple (μF : @Measure F (borel F))
    (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (i : Fin r) {w : Equiv.Perm (Fin (r + 1))} (hdesc : w i.succ < w i.castSucc)
    (P : KPPrincipalSeriesCharacter σ D ε)
    (hroot : KPTameRootCondition σ H c hA hσ P.centralCharacter w)
    {g : σ.Extension} (hg : projection σ g = permutation (r + 1) F w)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I)
    {g₂ : σ.Extension} (h₂ : projection σ g₂ = permutation (r + 1) F (simpleSwap i))
    (I₂ : KPPrincipalSeriesIntertwiner hn P (P.weylTwist h₂))
    (H₂ : HasKPIntertwiningIntegral hn P h₂ (kpInversionMeasure D hn h₂ μF) I₂)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj] :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsFiniteMeasureOnCompacts μ]
      [IsMulRightInvariant μ] [μ.IsOpenPosMeasure],
      LinearMap.range (kpWhittakerTranspose hn ψ I μ) ≤
        LinearMap.range (kpWhittakerTranspose hn ψ I₂ μ) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _
  have hπ : FML.ord F ((ϖ₀ : Fˣ) : F) = 1 := LocalField.ord_uniformizer F
  have hsr : simpleReflection i.castSucc i.succ = simpleSwap i := rfl
  obtain ⟨v, rfl⟩ : ∃ v, w = v * simpleSwap i :=
    ⟨w * simpleSwap i, by simp [simpleSwap, mul_assoc]⟩
  have h1 := GeneralLinear.permutationInversionCount_mul_simpleReflection (k := i.castSucc)
    (k' := i.succ) (by simp) hdesc
  have hss : v * simpleSwap i * simpleReflection i.castSucc i.succ = v := by
    rw [hsr, mul_assoc, simpleSwap, Equiv.swap_mul_self, mul_one]
  rw [hss] at h1
  have hs1 : permutationInversionCount (r + 1) (simpleSwap i) = 1 :=
    GeneralLinear.permutationInversionCount_simpleReflection (k := i.castSucc) (k' := i.succ)
      (by simp)
  have hlen : permutationInversionCount (r + 1) (v * simpleSwap i) =
      permutationInversionCount (r + 1) v + permutationInversionCount (r + 1) (simpleSwap i) := by
    rw [hs1]; omega
  obtain ⟨g₁, rfl⟩ : ∃ g₁, g = g₁ * g₂ := ⟨g * g₂⁻¹, by group⟩
  have h₁ : projection σ g₁ = permutation (r + 1) F v := by
    have he : projection σ g₁ = projection σ (g₁ * g₂) * (projection σ g₂)⁻¹ := by
      rw [map_mul, mul_inv_cancel_right]
    rw [he, hg, h₂, map_mul, mul_inv_cancel_right]
  have hroot₁ : KPTameRootCondition σ H c hA hσ (P.weylTwist h₂).centralCharacter v := by
    rw [KPPrincipalSeriesCharacter.centralCharacter_weylTwist]
    exact KPTameRootCondition.weylTwist H c hA hσ (k := i.castSucc) (k' := i.succ) (by simp)
      hdesc h₂ hroot
  have hPow₁ : (P.weylTwist h₂).PowerRootCondition hn ϖ₀ v :=
    (P.weylTwist h₂).powerRootCondition_of_norm hn H c hA hσ fun a b hab hwab =>
      (hroot₁ a b hab hwab).2
  obtain ⟨I₁, H₁⟩ := exists_hasKPIntertwiningIntegral_coordinate hn μF hμF hπ _ v rfl
    (P.weylTwist h₂) g₁ h₁ hPow₁
  have Hc := hasKPIntertwiningIntegral_comp_succ hn P h₁ h₂ hg hlen μF hμF
    (isKPIntertwiningHaarMeasure_kpInversionMeasure hn h₁ μF hμF)
    (isKPIntertwiningHaarMeasure_kpInversionMeasure hn h₂ μF hμF)
    (isKPIntertwiningHaarMeasure_kpInversionMeasure hn hg μF hμF) I₂ I₁ H₂ H₁
  have hIeq := HasKPIntertwiningIntegral.unique hn hI Hc
  have : FiniteDimensional ℂ (P.weylTwist h₂).torusRepresentation.obj.obj :=
    (P.weylTwist h₂).finiteDimensional_torusRepresentation hn
  rw [hIeq, kpWhittakerTranspose_comp hn ψ (P := P) (Q := P.weylTwist h₂) I₂ _ μ]
  exact LinearMap.range_comp_le_range _ _

section Rank

variable (hζ : (primitiveRoots n F).Nonempty) {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

set_option maxHeartbeats 16000000 in
include hH in
/-- **Theorem I.3.5 on a tame realization.** Let `r ≥ 1`, let `P` be tame and unit-symmetric with
an exceptional central character, and let `I` be the standard intertwiner for a lift of the longest
permutation (coordinate measure). For an additive character of conductor `𝒪`, the range of the
transpose `I♯` has dimension `kpFreeDotOrbitImageCount (r + 1) n c`. The upper bound comes from
`finrank_le_kpFreeDotOrbitImageCount`, since the range lies in the range of every simple transpose
at `P` (`range_kpWhittakerTranspose_le_simple`). The lower bound comes from
`exists_kpTameSupportedAt_range` and `kpFreeDotOrbitImageCount_le_finrank`. -/
theorem finrank_range_kpWhittakerTranspose_revPerm {D₀ : LocalSplitData (projection σ)}
    (hD₀ : IsKPNormalizedIntegralSplitData σ D₀ hn) [Fintype 𝓀[F]]
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1) (hr : 0 < r)
    (P : KPPrincipalSeriesCharacter σ D ε) (hP : P.IsTameUnitSymmetric c)
    (hexc : IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter)
    {g : σ.Extension} (hg : projection σ g = permutation (r + 1) F Fin.revPerm)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I)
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
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure],
      Module.finrank ℂ (LinearMap.range (kpWhittakerTranspose hn ψ I μ)) =
        kpFreeDotOrbitImageCount (r + 1) n c := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  intro _ _ μ _ _ _ _
  have hπ : FML.ord F ((ϖ₀ : Fˣ) : F) = 1 := LocalField.ord_uniformizer F
  have hroot := kpTameRootCondition_of_exceptional H c hA hσ hexc
  apply le_antisymm
  · refine finrank_le_kpFreeDotOrbitImageCount hn P c hP.1 _ fun i => ?_
    -- the simple intertwiner for `s_i` at `P`
    obtain ⟨g₂, h₂⟩ := projection_surjective σ (permutation (r + 1) F (simpleSwap i))
    have hdesc : (Fin.revPerm : Equiv.Perm (Fin (r + 1))) i.succ <
        (Fin.revPerm : Equiv.Perm (Fin (r + 1))) i.castSucc := by
      show Fin.rev i.succ < Fin.rev i.castSucc
      exact Fin.rev_lt_rev.mpr Fin.castSucc_lt_succ
    have hinv := hroot Fin.revPerm i.castSucc i.succ Fin.castSucc_lt_succ hdesc
    have hPow : P.PowerRootCondition hn ϖ₀ Fin.revPerm :=
      P.powerRootCondition_of_norm hn H c hA hσ fun a b hab hwab =>
        (hroot Fin.revPerm a b hab hwab).2
    have hrv : GeneralLinear.PositiveSpherical.rootValue F (P.exponentCharacter hn ϖ₀)
        i.castSucc i.succ < 1 := by
      rw [P.rootValue_exponentCharacter_simple hn (k := i.castSucc) (k' := i.succ) (by simp) hπ]
      exact hPow i.castSucc i.succ Fin.castSucc_lt_succ hdesc
    obtain ⟨I₂, H₂⟩ := P.exists_hasKPIntertwiningIntegral_simple hn (k := i.castSucc)
      (k' := i.succ) (by simp) h₂ μF hμF hπ hrv
    refine (kpWhittakerTranspose_simple_range_kpTameSimpleRangeProperty hn P i h₂ hζ hH ψ μF hμF
      hnull I₂ H₂ c hA hσ hn1 hexc (hP.kpSimpleUnitsCompatible hD₀ i h₂) hψ0 hy hψy hP.1 μ).mono
      hn P ?_
    exact range_kpWhittakerTranspose_le_simple hn ψ μF hμF H c hA hσ i hdesc P (hroot _) hg I hI
      h₂ I₂ H₂ μ
  · have hw1 : (Fin.revPerm : Equiv.Perm (Fin (r + 1))) ≠ 1 := by
      intro h
      have h0 := congrArg (fun w : Equiv.Perm (Fin (r + 1)) => w 0) h
      simp only [Equiv.Perm.one_apply] at h0
      have : (Fin.rev (0 : Fin (r + 1)) : ℕ) = 0 := congrArg Fin.val h0
      rw [Fin.val_rev] at this
      simp at this
      omega
    refine kpFreeDotOrbitImageCount_le_finrank hn P c _ Fin.revPerm fun m hm => ?_
    exact exists_kpTameSupportedAt_range hn hζ hH ψ hD₀ μF hμF hnull c hA hσ hn1 hψ0 hy hψy μ _
      Fin.revPerm rfl hw1 P hP (hroot _) g hg I hI m hm

end Rank

end Langlands.KazhdanPatterson
