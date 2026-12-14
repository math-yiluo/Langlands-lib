import Langlands.Analysis.QuadraticReflectionIntegral
import Langlands.Representation.RealReductive.CompactCartanFullFiniteHighestWeight
import Langlands.Representation.RealReductive.CompactCartanSingularSimpleRoot
import Langlands.Representation.RealReductive.CartanRootMultiplicity

/-! # The trace duals of positive compact Cartan roots as reflection directions -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Analysis

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {α β : 𝔱 →ₗ[ℝ] ℂ}

open private rootPairing_self_pos from Langlands.Representation.RealReductive.CompactCartanRhoDominance
open private exists_isSl2Triple_ellipticCartan from
  Langlands.Representation.RealReductive.EllipticCartanRootAlgebra

private theorem isRoot_reflectWeight_neg (hI : R.IsInnerType) (ht : R.IsCompactCartan 𝔱)
    (hα : R.IsRoot 𝔱 α) (hβ : R.IsRoot 𝔱 β) (hc : R.compactCartanCorootEvaluation α β < 0) :
    R.IsRoot 𝔱 (R.compactCartanReflectWeight α β) := by
  obtain ⟨e,he,f,hf,hs⟩ := exists_isSl2Triple_ellipticCartan R hI ht.isEllipticCartan hα
  let d := LieAlgebra.ad ℂ R.complexLieAlgebra
  have hw (γ : 𝔱 →ₗ[ℝ] ℂ) : R.compactCartanWeightSpace d γ = R.rootSpace 𝔱 γ := by
    ext x
    rw [R.mem_compactCartanWeightSpace, R.mem_rootSpace]
    rfl
  have hβ' : β ∈ R.compactCartanFullWeights 𝔱 d := by
    change R.compactCartanWeightSpace d β ≠ ⊥
    rw [hw]
    exact hβ.2
  obtain ⟨i,hi⟩ := R.isNilpotent_ad_of_mem_rootSpace ht hα.1 he
  obtain ⟨j,hj⟩ := R.isNilpotent_ad_of_mem_rootSpace ht (neg_ne_zero.mpr hα.1) hf
  obtain ⟨_,_,_,hr⟩ := R.compactCartanReflectWeight_mem_fullWeights_of_neg ht hα hβ'
    (compactCartanRootNegation R 𝔱 ht β hβ).1 he hf hs
    (fun x => ⟨i, by rw [show d e ^ i = 0 from hi]; rfl⟩)
    (fun x => ⟨j, by rw [show d f ^ j = 0 from hj]; rfl⟩) hc
  refine ⟨?_, ?_⟩
  · rw [← map_zero (R.compactCartanReflectWeight α)]
    exact (R.compactCartanReflectWeight_involutive ht hα).injective.ne
      hβ.1
  · rw [← hw]
    exact hr

theorem isRoot_compactCartanReflectWeight (hI : R.IsInnerType) (ht : R.IsCompactCartan 𝔱)
    (hα : R.IsRoot 𝔱 α) (hβ : R.IsRoot 𝔱 β) : R.IsRoot 𝔱 (R.compactCartanReflectWeight α β) := by
  rcases lt_trichotomy (R.compactCartanCorootEvaluation α β) 0 with h|h|h
  · exact R.isRoot_reflectWeight_neg hI ht hα hβ h
  · rwa [R.compactCartanReflectWeight_apply, h, zero_smul, sub_zero]
  · have hn := R.isRoot_reflectWeight_neg hI ht hα (compactCartanRootNegation R 𝔱 ht β hβ).2
      (by rw [map_neg]; exact neg_neg_of_pos h)
    rw [map_neg] at hn
    simpa only [neg_neg] using (compactCartanRootNegation R 𝔱 ht _ hn).2

/-- The positive definite phase form on a compact Cartan. -/
def compactCartanPhase (𝔱 : LieSubalgebra ℝ R.lieAlgebra) : LinearMap.BilinForm ℝ 𝔱 :=
  -(R.lieAlgebraTraceForm.comp 𝔱.incl.toLinearMap 𝔱.incl.toLinearMap)

open private negCartanTrace_pos negCartanTrace_compactCartanCorootMap from
  Langlands.Representation.RealReductive.CompactCartanWeightPairing

theorem compactCartanPhase_pos (ht : R.IsCompactCartan 𝔱) (x : 𝔱) (hx : x ≠ 0) :
    0 < R.compactCartanPhase 𝔱 x x := negCartanTrace_pos R 𝔱 ht hx

theorem compactCartanPhase_symm (𝔱 : LieSubalgebra ℝ R.lieAlgebra) :
    (R.compactCartanPhase 𝔱).IsSymm := by
  constructor
  intro x y
  exact congrArg Neg.neg (R.lieAlgebraTraceForm_symmetric x y)

theorem compactCartanPhase_coroot (ht : R.IsCompactCartan 𝔱) (α : 𝔱 →ₗ[ℝ] ℂ) (x : 𝔱) :
    R.compactCartanPhase 𝔱 (R.corootVector 𝔱 α) x = (α x).im := by
  rw [R.corootVector_eq_compactCartanCorootMap 𝔱 ht]
  exact negCartanTrace_compactCartanCorootMap R 𝔱 ht α x

private theorem eq_smul_of_coroot_eq_smul (ht : R.IsCompactCartan 𝔱)
    (hα : R.IsRoot 𝔱 α) (hβ : R.IsRoot 𝔱 β) (t : ℝ)
    (he : R.corootVector 𝔱 β = t • R.corootVector 𝔱 α) : β = t • α := by
  ext x
  apply Complex.ext
  · simp [Complex.real_smul, (compactCartanRootNegation R 𝔱 ht β hβ).1,
      (compactCartanRootNegation R 𝔱 ht α hα).1]
  · rw [LinearMap.smul_apply, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rw [
      ← R.compactCartanPhase_coroot ht β, ← R.compactCartanPhase_coroot ht α,
      he, map_smul, LinearMap.smul_apply, smul_eq_mul]

private theorem coroot_reflection (ht : R.IsCompactCartan 𝔱) (α β : 𝔱 →ₗ[ℝ] ℂ) :
    let v := R.corootVector 𝔱 α
    let w := R.corootVector 𝔱 β
    let B := R.compactCartanPhase 𝔱
    w - (2 / B v v * B w v) • v = R.corootVector 𝔱 (R.compactCartanReflectWeight α β) := by
  dsimp only
  rw [R.compactCartanPhase_coroot ht, R.compactCartanPhase_coroot ht,
    R.compactCartanReflectWeight_apply, R.compactCartanCorootEvaluation_apply]
  simp only [rootPairing, R.corootVector_eq_compactCartanCorootMap 𝔱 ht, map_sub, map_smul]

theorem isReflectionList_corootVector (hI : R.IsInnerType) (ht : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {L : List (𝔱 →ₗ[ℝ] ℂ)} (hL : L.Nodup)
    (hm : ∀ α, α ∈ L ↔ α ∈ Δ) :
    IsReflectionList (R.compactCartanPhase 𝔱) (L.map (R.corootVector 𝔱)) := by
  have hr (α : 𝔱 →ₗ[ℝ] ℂ) (ha : α ∈ L) := hΔ.isRoot R 𝔱 ((hm α).mp ha)
  refine ⟨List.Nodup.map_on ?_ hL, ?_, ?_, ?_⟩
  · intro α ha β hb he
    simpa using R.eq_smul_of_coroot_eq_smul ht (hr β hb) (hr α ha) 1 (by simpa using he)
  · intro v hv
    obtain ⟨α, ha, rfl⟩ := List.mem_map.mp hv
    intro hz
    have hp := rootPairing_self_pos R ht (hr α ha)
    simp [rootPairing, hz] at hp
  · intro v hv w hw t he
    obtain ⟨α, ha, rfl⟩ := List.mem_map.mp hv
    obtain ⟨β, hb, rfl⟩ := List.mem_map.mp hw
    have hh := R.eq_smul_of_coroot_eq_smul ht (hr α ha) (hr β hb) t he
    rcases R.hasReducedCartanRoots ht.isThetaStableCartan (hr α ha) (hr β hb) hh with h|h
    · rw [h]
    · have hp := (hm α).mp ha
      have hq := (hm β).mp hb
      obtain ⟨x, _, rfl⟩ := hΔ
      rw [h] at hq
      exact False.elim ((not_lt_of_ge hp.2.le) (by simpa using hq.2))
  · intro v hv w hw
    obtain ⟨α, ha, rfl⟩ := List.mem_map.mp hv
    obtain ⟨β, hb, rfl⟩ := List.mem_map.mp hw
    dsimp only
    rw [R.coroot_reflection ht α β]
    rcases R.mem_or_neg_mem_of_isPositiveSystem ht hΔ
      (R.isRoot_compactCartanReflectWeight hI ht (hr α ha) (hr β hb)) with h|h
    · exact Or.inl (List.mem_map.mpr ⟨_,(hm _).mpr h,rfl⟩)
    · right
      refine List.mem_map.mpr ⟨_,(hm _).mpr h,?_⟩
      simp only [R.corootVector_eq_compactCartanCorootMap 𝔱 ht, map_neg]

open MeasureTheory Filter Module
open scoped ContDiff _root_.Topology

/-- The compact Cartan quadratic integral detects the derivative in all
positive coroot directions, with a constant independent of the amplitude. -/
theorem compactCartanPhase_limit (hp : QuadraticStationaryPhaseStatement.{u})
    (hg : ReflectionGaussianStatement.{u}) (hI : R.IsInnerType) (ht : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) {L : List (𝔱 →ₗ[ℝ] ℂ)} (hL : L.Nodup)
    (hm : ∀ α, α ∈ L ↔ α ∈ Δ) [MeasurableSpace 𝔱] [BorelSpace 𝔱]
    (ν : Measure 𝔱) [ν.IsAddHaarMeasure] :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a f : 𝔱 → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a → a =ᶠ[𝓝 0] f →
      Tendsto (quadraticNormalize (2 * L.length + finrank ℝ 𝔱)
        (quadraticIntegral ν (R.compactCartanPhase 𝔱)
          (reflectionAmplitude (R.compactCartanPhase 𝔱) (L.map (R.corootVector 𝔱)) a)))
        (𝓝[>] 0) (𝓝 (c * L.foldr (fun α (g : 𝔱 → ℂ) X =>
          deriv (fun s : ℝ => g (X + s • R.corootVector 𝔱 α)) 0) f 0)) := by
  have h := quadraticReflection_limit ν hp hg _ (R.compactCartanPhase_symm 𝔱)
    (R.compactCartanPhase_pos ht) (R.isReflectionList_corootVector hI ht hΔ hL hm)
  simpa only [List.length_map, directionWord, List.foldr_map, lineDeriv] using h

end Langlands.RealReductive.RealReductiveGroup
