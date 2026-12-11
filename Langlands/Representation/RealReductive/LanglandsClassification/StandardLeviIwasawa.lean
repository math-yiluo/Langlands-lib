import Langlands.Representation.RealReductive.LanglandsClassification.MinimalIwasawaCoordinates
import Langlands.Representation.RealReductive.LanglandsClassification.StandardParabolicClosedChamber
import Langlands.Representation.RealReductive.ParabolicNilradicalExpChart
import Langlands.Representation.RealReductive.ParabolicNilradicalLangMap
import Langlands.Representation.RealReductive.SphericalFunctionProduct
import Langlands.Representation.RealReductive.ZeroLeviMinimalPair

/-! # The standard parabolic and zero-Levi Iwasawa coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean
open private adOp_mapsTo_nilradical from
  Langlands.Representation.RealReductive.ParabolicNilradicalTrace
open private zeroLeviSplitProjection_of_mem zeroLeviSplitProjection_vanishes from
  Langlands.Representation.RealReductive.ZeroLeviMinimalPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P P₀ : ParabolicPair R}

private theorem standard_regular_closed (hStd : P.IsStandardIn P₀) :
    ∀ α ∈ P₀.positiveRoots, 0 ≤ α (Submodule.inclusion hStd.1 P.regularElement) :=
  (standardParabolicClosedChamber P P₀ hStd P.regularElement (fun _ hα => hα.2)).1

private theorem standard_nilradical_eq (hStd : P.IsStandardIn P₀) :
    P.nilradical = ⨆ α ∈ P₀.positiveRoots_finite.toFinset.filter
      (fun α => 0 < α (Submodule.inclusion hStd.1 P.regularElement)), P₀.rootSpace α := by
  classical
  let H := Submodule.inclusion hStd.1 P.regularElement
  rw [P.nilradical_eq_positiveLieAdEigenspaces_of_openChamber (H := P.regularElement)
    (fun _ hα => hα.2)]
  change (⨆ (μ : ℝ) (_ : 0 < μ),
    R.lieAlgebra.toSubmodule ⊓ (adOp (H : 𝔸)).eigenspace μ) = _
  rw [P₀.iSup_positiveLieAdEigenspace_eq]
  refine le_antisymm (iSup₂_le fun α hα => ?_) (iSup₂_le fun α hα => ?_)
  · by_cases hBot : P₀.rootSpace α = ⊥
    · rw [hBot]
      exact bot_le
    have hNe : α ≠ 0 := by
      intro he
      rw [he, LinearMap.zero_apply] at hα
      exact lt_irrefl _ hα
    have hRoot : P₀.IsRoot α := ⟨hNe, hBot⟩
    have hPos : α ∈ P₀.positiveRoots := by
      rcases lt_or_gt_of_ne (P₀.isRoot_apply_regularElement_ne_zero hRoot) with hNeg | hPos
      · have hn : -α ∈ P₀.positiveRoots :=
          ⟨P₀.isRoot_neg hRoot, by simpa only [LinearMap.neg_apply, neg_pos] using hNeg⟩
        have hNot := standard_regular_closed hStd (-α) hn
        rw [LinearMap.neg_apply, neg_nonneg] at hNot
        exact (not_lt_of_ge hNot hα).elim
      · exact ⟨hRoot, hPos⟩
    exact le_iSup₂_of_le α
      (Finset.mem_filter.mpr ⟨P₀.positiveRoots_finite.mem_toFinset.mpr hPos, hα⟩) le_rfl
  · exact le_iSup₂_of_le α (Finset.mem_filter.mp hα).2 le_rfl

theorem nilradical_le_of_standard (hStd : P.IsStandardIn P₀) :
    P.nilradical ≤ P₀.nilradical := by
  rw [standard_nilradical_eq hStd]
  exact iSup₂_le fun α hα => le_iSup₂_of_le α
    (P₀.positiveRoots_finite.mem_toFinset.mp (Finset.mem_filter.mp hα).1) le_rfl

theorem nilradicalSubgroup_le_of_standard (hStd : P.IsStandardIn P₀) :
    P.nilradicalSubgroup ≤ P₀.nilradicalSubgroup := Subgroup.closure_mono (by
  rintro _ ⟨W, hW, rfl⟩
  exact ⟨W, nilradical_le_of_standard hStd hW, rfl⟩)

theorem zeroLeviMinimalPair_nilradical_le (hmin : P₀.IsMinimal)
    (hle : P.splitPart ≤ P₀.splitPart) :
    (P₀.zeroLeviMinimalPair P hmin hle).nilradical ≤ P₀.nilradical := by
  refine iSup₂_le fun β hβ => ?_
  rw [P₀.rootSpace_zeroLeviMinimalPair P hmin hle hβ.1.1]
  let α := β.comp (P₀.zeroLeviSplitProjection P hmin hle)
  have hα := (zeroLeviMinimalPositiveRoots P₀ P hmin hle α).mpr ⟨β, hβ, rfl⟩
  exact le_iSup₂_of_le α hα.1 le_rfl

private theorem standard_sum_nonvanishingRoot (hStd : P.IsStandardIn P₀)
    (T : P₀.splitPart) :
    (∑ α ∈ P₀.positiveRoots_finite.toFinset.filter
      (fun α => 0 < α (Submodule.inclusion hStd.1 P.regularElement)),
      (Module.finrank ℝ (P₀.rootSpace α) : ℝ) * α T) =
    2 * P.rho ⟨P.splitProj T, P.splitProj_mem T⟩ := by
  classical
  let s := P₀.positiveRoots_finite.toFinset.filter
    (fun α => 0 < α (Submodule.inclusion hStd.1 P.regularElement))
  let Y : P.leviLieSubalgebra := ⟨T, P.mem_leviLie.mpr
    ⟨P₀.splitPart_le T.property, fun X hX => P₀.commute T T.property X (hStd.1 hX)⟩⟩
  have hIndep : iSupIndep fun α : s => P₀.rootSpace α :=
    P₀.iSupIndep_rootSpace.comp Subtype.val_injective
  have hTrace := LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup s hIndep
    (fun α => P₀.adOp_mem_rootSpace_self (β := α) T) P.nilradical
    (standard_nilradical_eq hStd) (adOp_mapsTo_nilradical P Y)
  simp only [P₀.trace_adOp_restrict_rootSpace] at hTrace
  exact hTrace.symm.trans (P.leviNilradicalTrace_eq Y)

/-- The ambient half-sum decomposes into the standard parabolic half-sum
and the half-sum in its zero Levi. -/
theorem standard_rho_split (hStd : P.IsStandardIn P₀) (hmin : P₀.IsMinimal)
    (T : P₀.splitPart) :
    P₀.rho T = P.rho ⟨P.splitProj T, P.splitProj_mem T⟩ +
      (P₀.zeroLeviMinimalPair P hmin hStd.1).rho (P₀.zeroLeviSplitProjection P hmin hStd.1 T) := by
  classical
  let H := Submodule.inclusion hStd.1 P.regularElement
  let Q := P₀.zeroLeviMinimalPair P hmin hStd.1
  let π := P₀.zeroLeviSplitProjection P hmin hStd.1
  have hπ : Function.Surjective π :=
    fun Y => ⟨⟨Y, Y.property.1⟩, zeroLeviSplitProjection_of_mem P₀ P hmin hStd.1 Y⟩
  have hsum : (∑ β ∈ Q.positiveRoots_finite.toFinset,
      (Module.finrank ℝ (Q.rootSpace β) : ℝ) * β (π T)) =
      ∑ α ∈ P₀.positiveRoots_finite.toFinset.filter (fun α => ¬ 0 < α H),
        (Module.finrank ℝ (P₀.rootSpace α) : ℝ) * α T := by
    refine Finset.sum_bij (fun β _ => β.comp π) ?_ ?_ ?_ ?_
    · intro β hβ
      have h := (zeroLeviMinimalPositiveRoots P₀ P hmin hStd.1 (β.comp π)).mpr
        ⟨β, Q.positiveRoots_finite.mem_toFinset.mp hβ, rfl⟩
      exact Finset.mem_filter.mpr ⟨P₀.positiveRoots_finite.mem_toFinset.mpr h.1,
        fun hp => hp.ne' h.2⟩
    · intro β _ γ _ h
      exact LinearMap.ext fun Y => by
        obtain ⟨X, rfl⟩ := hπ Y
        exact LinearMap.congr_fun h X
    · intro α hα
      obtain ⟨ha, hp⟩ := Finset.mem_filter.mp hα
      have ha' := P₀.positiveRoots_finite.mem_toFinset.mp ha
      have hz := le_antisymm (le_of_not_gt hp) (standard_regular_closed hStd α ha')
      obtain ⟨β, hβ, he⟩ := (zeroLeviMinimalPositiveRoots P₀ P hmin hStd.1 α).mp ⟨ha', hz⟩
      exact ⟨β, Q.positiveRoots_finite.mem_toFinset.mpr hβ, he⟩
    · intro β hβ
      have hβ' := Q.positiveRoots_finite.mem_toFinset.mp hβ
      rw [P₀.rootSpace_zeroLeviMinimalPair P hmin hStd.1 hβ'.1.1]
      rfl
  change P₀.rho T = _ + Q.rho (π T)
  rw [P₀.rho_apply, Q.rho_apply, hsum,
    ← Finset.sum_filter_add_sum_filter_not _ (fun α => 0 < α H), standard_sum_nonvanishingRoot hStd]
  ring

theorem standard_rho_add (hStd : P.IsStandardIn P₀) (hmin : P₀.IsMinimal)
    (X : P.splitPart) (L : (P₀.zeroLeviMinimalPair P hmin hStd.1).splitPart) :
    P₀.rho (Submodule.inclusion hStd.1 X + ⟨L, L.property.1⟩) =
      P.rho X + (P₀.zeroLeviMinimalPair P hmin hStd.1).rho L := by
  rw [standard_rho_split hStd hmin, map_add, zeroLeviSplitProjection_vanishes,
    zeroLeviSplitProjection_of_mem, zero_add]
  congr 1
  apply congrArg P.rho
  apply Subtype.ext
  change P.splitProj ((X : 𝔸) + L) = X
  rw [map_add, P.splitProj_of_mem X.property, LinearMap.mem_ker.mp L.property.2, add_zero]

theorem minimalIwasawa_projection_nilradical_mul (hmin : P₀.IsMinimal)
    (n : P₀.nilradicalSubgroup) (g : G) :
    (P₀.minimalIwasawaCoordinates hmin).projection ((n : G) * g) =
      (P₀.minimalIwasawaCoordinates hmin).projection g := by
  obtain ⟨Y, rfl⟩ := P₀.nilradicalExpHomeomorph.surjective n
  have hY : (Y : 𝔸) ∈ R.lieAlgebra :=
    (show P₀.nilradical ≤ R.lieAlgebra.toSubmodule from
      iSup₂_le fun _ _ => inf_le_left) Y.property
  let Z : R.lieAlgebra := ⟨Y, hY⟩
  have hZ : Z ∈ R.iwasawaNilpotentSpace
      ((P₀.minimalIwasawaCoordinates hmin).direction : R.lieAlgebra) := by
    change Z ∈ R.iwasawaNilpotentSpace P₀.regularLie
    rw [← P₀.nilradical_comap_eq_iwasawaNilpotentSpace]
    exact Y.property
  exact (P₀.minimalIwasawaCoordinates hmin).projection_exp_nilpotent_mul ⟨Z, hZ⟩ g

/-- In the ambient Iwasawa projection of `m exp X n k`, the zero-Levi
projection of `m` adds to the split coordinate `X`. -/
theorem standard_iwasawa_projection (hStd : P.IsStandardIn P₀) (hmin : P₀.IsMinimal)
    (m : P.zeroLeviSubgroup) (X : P.splitPart) (n : P.nilradicalSubgroup) (k : R.maximalCompact) :
    let Q := P₀.zeroLeviMinimalPair P hmin hStd.1
    let hQ := P₀.zeroLeviMinimalPair_isMinimal P hmin hStd.1
    let d := P₀.minimalIwasawaCoordinates hmin
    let dM := Q.minimalIwasawaCoordinates hQ
    let L := (Q.minimalIwasawaSplitEquiv hQ).symm (dM.projection m)
    d.projection ((m : G) * P.splitPartExp X * n * k) =
      P₀.minimalIwasawaSplitEquiv hmin (Submodule.inclusion hStd.1 X + ⟨L, L.property.1⟩) := by
  intro Q hQ d dM L
  let e := P₀.minimalIwasawaSplitEquiv hmin
  obtain ⟨Z, Y, j, hm⟩ := dM.exists_iwasawa_factors m
  have hZ : dM.projection m = Z := hm ▸ dM.projection_factors Z Y j
  let L₀ : P₀.splitPart := ⟨L, L.property.1⟩
  let X₀ := Submodule.inclusion hStd.1 X
  let a := R.exp (e L₀ : R.lieAlgebra)
  let b := R.exp (e X₀ : R.lieAlgebra)
  let n₁ : G := (P.zeroLevi.exp (Y : P.zeroLevi.lieAlgebra) : G)
  let j₀ : P.leviSubgroup := ⟨((j : P.zeroLeviSubgroup) : G), (j : P.zeroLeviSubgroup).property.1⟩
  let jK : R.maximalCompact := ⟨j₀, by
    change (j : P.zeroLeviSubgroup) ∈ R.maximalCompact.subgroupOf P.zeroLeviSubgroup
    exact P.zeroLevi_maximalCompact ▸ j.property⟩
  have hExp : (P.zeroLevi.exp (Z : P.zeroLevi.lieAlgebra) : G) = a := by
    apply R.toUnits_injective
    rw [← P.zeroLevi_toUnits_apply, P.zeroLevi.toUnits_exp, R.toUnits_exp]
    congr 1
    change ((Z : P.zeroLevi.lieAlgebra) : 𝔸) = (L : 𝔸)
    rw [show L = (Q.minimalIwasawaSplitEquiv hQ).symm Z from
      congrArg (Q.minimalIwasawaSplitEquiv hQ).symm hZ]
    rfl
  have hm' : (m : G) = a * n₁ * (jK : G) := by
    simpa only [Subgroup.coe_mul, hExp] using congrArg (fun z : P.zeroLeviSubgroup => (z : G)) hm
  have hn₁ : n₁ ∈ P₀.nilradicalSubgroup := by
    let W : R.lieAlgebra := ⟨Y, (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp
      (Y : P.zeroLevi.lieAlgebra).property).1.1⟩
    have hn₁eq : R.exp W = n₁ := by
      apply R.toUnits_injective
      rw [R.toUnits_exp, ← P.zeroLevi_toUnits_apply, P.zeroLevi.toUnits_exp]
    rw [← hn₁eq]
    apply P₀.exp_mem_nilradicalSubgroup
    apply zeroLeviMinimalPair_nilradical_le hmin hStd.1
    have hY := Y.property
    change (Y : P.zeroLevi.lieAlgebra) ∈ P.zeroLevi.iwasawaNilpotentSpace Q.regularLie at hY
    rw [← Q.nilradical_comap_eq_iwasawaNilpotentSpace] at hY
    exact hY
  have hb : (P.splitPartExp X : G) = b := P.coe_splitPartExp X
  have hc : Commute (m : G) (P.splitPartExp X : G) :=
    congrArg (fun z : P.leviSubgroup => (z : G)) (P.commute_splitPartExp ⟨m, m.property.1⟩ X).eq
  let n₂ := P.nilradicalLeviConj j₀ n
  have hn₂ : (n₂ : G) ∈ P₀.nilradicalSubgroup := nilradicalSubgroup_le_of_standard hStd n₂.property
  have hjn : (jK : G) * n = (n₂ : G) * jK := by simp [n₂, jK, mul_assoc]
  have hprod : (m : G) * P.splitPartExp X * n * k =
      b * (a * ((n₁ * n₂) * ((jK : G) * k))) := by
    rw [hc.eq, hb, hm']
    simp only [hjn, mul_assoc]
  have hp : d.projection (n₁ * n₂ * ((jK : G) * k)) = d.projection ((jK * k : R.maximalCompact) : G) :=
    minimalIwasawa_projection_nilradical_mul hmin ⟨n₁ * n₂, P₀.nilradicalSubgroup.mul_mem hn₁ hn₂⟩
      ((jK * k : R.maximalCompact) : G)
  rw [hprod, d.projection_exp_split_mul, d.projection_exp_split_mul, hp,
    d.projection_coe_compact (jK * k), add_zero]
  exact (map_add e _ _).symm

end Langlands.RealReductive.ParabolicPair
