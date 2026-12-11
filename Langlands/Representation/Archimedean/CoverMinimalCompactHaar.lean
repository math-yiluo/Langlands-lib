import Langlands.Representation.Archimedean.CoverInducedCompactHaar
import Langlands.Representation.Archimedean.CoverMinimalCompactSmoothExtension
import Langlands.HarmonicAnalysis.Distribution.RenardHeckeCompactHaar

/-!
# Right Levi covariance in the minimal compact Haar picture

Right translations and the coefficient operators act continuously on compact
Haar `L²`. Their equalizer is closed and recovers pointwise covariance
whenever the Haar vector has a continuous representative.
-/

noncomputable section

open Function MeasureTheory Set
open Langlands.Analysis Langlands.RealReductive
open Langlands.HarmonicAnalysis.Distribution.RenardHecke

namespace Langlands.Archimedean

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (P : ParabolicPair R) (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (τ : P.coverM p →* (W →L[ℂ] W))
  [CompactSpace (R.coverMaximalCompact p)]
  [MeasurableSpace (R.coverMaximalCompact p)] [BorelSpace (R.coverMaximalCompact p)]
  [SecondCountableTopology (R.coverMaximalCompact p)]
  (μ : Measure (R.coverMaximalCompact p)) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]

local notation "K" => R.coverMaximalCompact p
local notation "H" => Lp W 2 μ
local notation "V" => InducedFamilyCompactPicture p P τ
local notation "ιM" => Subgroup.inclusion (P.coverM_le_coverMaximalCompact_of_minimal p hP)
local notation "J" => ContinuousMap.toLp (E := W) 2 μ ℂ

private def rightTranslateLp (k : K) : H →L[ℂ] H :=
  letI : μ.IsMulRightInvariant := isMulRightInvariant_of_compact μ
  (Lp.compMeasurePreservingₗᵢ ℂ (fun a => a * k) (measurePreserving_mul_right μ k)).toContinuousLinearMap

private theorem rightTranslateLp_toLp (k : K) (f : C(K, W)) :
    rightTranslateLp p μ k (J f) = J (compactRightTranslate k f) := by
  let : μ.IsMulRightInvariant := isMulRightInvariant_of_compact μ
  let hk := measurePreserving_mul_right μ k
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (J f) hk).trans ?_
  exact (hk.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp μ f)).trans
    (ContinuousMap.coeFn_toLp μ (compactRightTranslate k f)).symm

omit [IsTopologicalGroup E] [μ.IsHaarMeasure] in
private theorem compLpL_toLp (L : W →L[ℂ] W) (f : C(K, W)) :
    L.compLpL 2 μ (J f) = J ⟨fun k => L (f k), L.continuous.comp f.continuous⟩ := by
  apply Lp.ext
  refine (L.coeFn_compLpL (J f)).trans ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ
      (⟨fun k => L (f k), L.continuous.comp f.continuous⟩ : C(K, W))]
    with k hk hL
  exact (congrArg L hk).trans hL.symm

/-- The compact Haar vectors satisfying right covariance under the minimal Levi. -/
def minimalCompactHaar : Submodule ℂ H :=
  ⨅ m : P.coverM p, (rightTranslateLp (W := W) p μ (ιM m) - (τ m⁻¹).compLpL 2 μ).ker

omit [SecondCountableTopology K] in
theorem isClosed_minimalCompactHaar :
    IsClosed (minimalCompactHaar p P hP τ μ : Set H) := by
  simp only [minimalCompactHaar, Submodule.coe_iInf]
  exact isClosed_iInter fun _ => ContinuousLinearMap.isClosed_ker _

/-- For continuous functions, pointwise and Haar right covariance agree. -/
theorem toLp_mem_minimalCompactHaar_iff (f : C(K, W)) :
    J f ∈ minimalCompactHaar p P hP τ μ ↔
      ∀ m : P.coverM p, ∀ k : K, f (k * ιM m) = τ m⁻¹ (f k) := by
  simp only [minimalCompactHaar, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ m : P.coverM p,
    rightTranslateLp p μ (ιM m) (J f) - (τ m⁻¹).compLpL 2 μ (J f) = 0) ↔ _
  simp only [sub_eq_zero, rightTranslateLp_toLp, compLpL_toLp, ContinuousMap.toLp_inj]
  constructor
  · intro h m k
    exact congrArg (fun u : C(K, W) => u k) (h m)
  · intro h m
    exact ContinuousMap.ext (h m)

local notation "j" => inducedFamilyCompactToLp p P hp τ μ

include hp in
theorem inducedFamilyCompactToLp_mem_minimalCompactHaar (v : V) :
    j v ∈ minimalCompactHaar p P hP τ μ := by
  apply (toLp_mem_minimalCompactHaar_iff p P hP τ μ _).mpr
  intro m k
  simp only [inducedFamilyCompactRightWord_nil_apply]
  exact (inducedFamilyToCompactSmooth p hp P τ v).property.2 k (m : E) (ιM m).property m.property

/-- A smooth representative of a covariant Haar class is a compact
restriction of a normalized minimal parabolic section. -/
theorem exists_inducedFamilyCompactToLp_eq_of_minimal (f : C(K, W))
    (hf : IsSmoothAlong (R.compactOneParameter p) f) (hcov : J f ∈ minimalCompactHaar p P hP τ μ) :
    ∃ v : V, j v = J f := by
  let u : P.compactSmooth p τ := ⟨f, hf, fun k m hmk hm =>
    (toLp_mem_minimalCompactHaar_iff p P hP τ μ f).mp hcov ⟨m, hm⟩ k⟩
  obtain ⟨v, hv⟩ := surjective_inducedFamilyToCompactSmooth_of_minimal p P hp hP τ u
  refine ⟨v, congrArg J (ContinuousMap.ext fun k => ?_)⟩
  rw [inducedFamilyCompactRightWord_nil_apply]
  exact congrArg (fun s : P.compactSmooth p τ => s.val k) hv

end Langlands.Archimedean
