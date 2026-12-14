import Langlands.Representation.RealReductive.CompactCartanGramDeformation

/-! # The signature formula for lowest Verma weight spaces -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Archimedean HarishChandraPair Zuckerman Module
open Langlands.Algebra.HarishChandra Zuckerman.CochainFamily
open private rho_isImaginary from Langlands.Representation.RealReductive.CompactCartanShiftCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hd : R.IsPositiveSystem 𝔱 Δ)
  {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀) (hΔ : Δ = R.positiveRootsOf 𝔱 X₀)
  (lam : 𝔱 →ₗ[ℝ] ℂ)

local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "V" => R.CompactCartanLowestVerma Δ X₀ lam
local notation "d" => R.compactCartanLowestVermaAction Δ X₀ lam

/-- The normalized form has signed partition coefficients as its weight signatures. -/
def HasSignedVermaForm (Δ : Set W) (X₀ : 𝔱) (lam : W) : Prop :=
  ∃ B, R.IsNormalizedLowestVermaForm Δ X₀ lam B ∧ ∀ χ : W,
    HasInertia (restrictPairing B (R.compactCartanWeightSpace
      (R.compactCartanLowestVermaAction Δ X₀ lam) χ))
      (signedPartitions R.vermaRootSign Δ (χ - (lam + rho Δ)))

include ht hd hX₀ hΔ

theorem verma_weight_nondegenerate (him : ∀ X, (lam X).re = 0)
    (hdom : R.IsDominant 𝔱 Δ lam) {B} (hB : R.IsNormalizedLowestVermaForm Δ X₀ lam B)
    (χ : W) (y : V) (hy : y ∈ R.compactCartanWeightSpace d χ)
    (hz : ∀ z ∈ R.compactCartanWeightSpace d χ, B y z = 0) : y = 0 := by
  obtain ⟨hk, hw, hc⟩ := R.compactCartanLowestVermaAction_unit hΔ lam
  have hu : R.compactCartanLowestVermaUnit Δ X₀ lam ∈ R.compactCartanWeightSpace d (lam + rho Δ) :=
    R.mem_compactCartanWeightSpace_iff_complex.mpr hw
  have htop := (R.compactCartanWeightSpaces_of_cyclic_lowestWeight ht hd hu hk hc).1.1
  apply (R.isSimpleLowestVerma ht hd hX₀ hΔ him hdom).injective_form hB
  rw [map_zero]
  apply LinearMap.ext
  intro z
  suffices (⊤ : Submodule ℂ V) ≤ LinearMap.ker (B y) from this Submodule.mem_top
  rw [← htop]
  refine iSup_le fun ψ v hv => ?_
  by_cases he : χ = ψ
  · subst ψ
    exact hz v hv
  exact R.verma_weight_orthogonal ht hd hΔ lam him hB.1 χ ψ he y hy v hv

set_option maxHeartbeats 1000000 in
theorem hasSignedVermaForm (him : ∀ X, (lam X).re = 0) (hs : R.IsStrictlyDominant 𝔱 Δ lam) :
    R.HasSignedVermaForm Δ X₀ lam := by
  classical
  let μ := gramParameter lam
  have hi (t : ℝ) (X : 𝔱) : (μ t X).re = 0 := by
    simp only [μ, gramParameter, LinearMap.smul_apply, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_im, him, zero_mul, mul_zero, sub_zero]
  have hp (t : ℝ) : R.IsDominant 𝔱 Δ (μ t) := by
    intro α hα
    simp only [rootPairing, μ, gramParameter, LinearMap.smul_apply, Complex.real_smul,
      Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, zero_mul, add_zero]
    exact mul_nonneg (sq_nonneg _) (hs α hα).le
  choose B hB using fun t => R.exists_normalizedLowestVermaForm ht hd hX₀ hΔ (lam := μ t)
    (fun X => by simp [hi, rho_isImaginary R ht hd])
  obtain ⟨E, hE⟩ := R.exists_gramRootFamily ht hd
  have ho := hE.operators ht hd hΔ him hs hB
  have he : ∀ α : W, R.vermaRootSign α = 1 ∨ R.vermaRootSign α = -1 := by
    intro α
    unfold vermaRootSign
    split <;> simp
  have hμ : μ 0 = lam := by simp [μ, gramParameter]
  suffices R.HasSignedVermaForm Δ X₀ (μ 0) by rwa [hμ] at this
  refine ⟨B 0, hB 0, fun χ => ?_⟩
  let δ := χ - (μ 0 + rho Δ)
  let p : (W) →+ ℝ := { toFun := fun γ => (γ X₀).im, map_zero' := rfl, map_add' _ _ := rfl }
  have hpos : ∀ γ ∈ Δ, 0 < p γ := by rw [hΔ]; exact fun _ hγ => hγ.2
  have hfin : Δ.Finite := (R.positiveRootsFinset ht hd).finite_toSet.subset
    fun _ hγ => (R.mem_positiveRootsFinset ht hd).mpr hγ
  let : Finite (Partitions Δ δ) := finite_partitions p hpos hfin δ
  let D := fun t => R.compactCartanLowestVermaAction Δ X₀ (μ t)
  let U := fun t => R.compactCartanWeightSpace (D t) (μ t + rho Δ + δ)
  have hf (t) := R.compactCartanLowestVerma_weight_formula ht hX₀ hΔ (μ t) (μ t + rho Δ + δ)
  let : ∀ t, FiniteDimensional ℂ (U t) := fun t => (hf t).1
  have hdim (t) : finrank ℂ (U t) = Nat.card (Partitions Δ δ) := by
    rw [show finrank ℂ (U t) = _ from (hf t).2, add_sub_cancel_left]
    rfl
  have hspan (t) : Submodule.span ℂ (Set.range fun w : WeightWords Δ δ =>
      wordOp (fun i => gramScale t • D t (E i)) w.val
        (R.compactCartanLowestVermaUnit Δ X₀ (μ t))) = U t := by
    obtain ⟨hk, hw, hc⟩ := R.compactCartanLowestVermaAction_unit hΔ (μ t)
    have hu : R.compactCartanLowestVermaUnit Δ X₀ (μ t) ∈
        R.compactCartanWeightSpace (D t) (μ t + rho Δ) :=
      R.mem_compactCartanWeightSpace_iff_complex.mpr hw
    exact hE.span_weightWords ht hd hu hk hc (gramScale_ne_zero t) δ
  have hres := ho.partition_inertia (ε := R.vermaRootSign) he δ U hdim hspan
    (fun t => R.verma_weight_nondegenerate ht hd hX₀ hΔ (μ t) (hi t) (hp t) (hB t) _) 0
  have hu : U 0 = R.compactCartanWeightSpace (D 0) χ := by
    unfold U δ
    exact congrArg (R.compactCartanWeightSpace (D 0)) (by abel)
  rw [hu] at hres
  exact hres

local notation "t" => R.complexCartanInK ht
local notation "C" => R.compactPositiveRootsFinset ht hd

set_option maxHeartbeats 1000000 in
theorem lowestVerma_unitarizable_of_concentration [ConnectedSpace G]
    (him : ∀ X, (lam X).re = 0) (hs : R.IsStrictlyDominant 𝔱 Δ lam)
    (hv : ∀ (F : ModuleRep.{v,u,u} R.compactPair) [FiniteDimensional ℂ F.Space],
      ∀ i, i ≠ (C).card → Subsingleton (relativeLieAlgebraCohomology (homAction d F) t i)) :
    R.harishChandraPair.IsUnitarizable (groupAction d t (C).card) (lieAction d t (C).card) := by
  obtain ⟨B, hB, hw⟩ := R.hasSignedVermaForm ht hd hX₀ hΔ lam him hs
  refine R.lowestVerma_unitarizable_of_signature ht hd hX₀ hΔ lam _ him hB.1
    (R.hasVermaSignatureProduct_signedPartitions ht hd lam) ?_ hv
  intro χ a ha
  rcases ha with rfl | rfl
  · simp only [Int.cast_one, one_mul]
    exact (hw χ).1
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul]
    exact (hw χ).2

end Langlands.RealReductive.RealReductiveGroup
