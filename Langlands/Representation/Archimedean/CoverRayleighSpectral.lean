import Langlands.Analysis.LocallyFiniteSymmetric
import Langlands.Representation.Archimedean.CoverRayleighCasimir
import Langlands.Representation.Archimedean.CoverRayleighTest

/-! # Spectral and dense range properties for the Frobenius test -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Analysis Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped InnerProductSpace

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
open Langlands.Analysis.LocallyFiniteSymmetric

private theorem expansion {M H : Type*} [AddCommGroup M] [Module ℂ M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : M →ₗ[ℂ] H) (hi : Injective j) (A : Module.End ℂ M)
    (hs : ∀ u v, ⟪j (A u), j v⟫_ℂ = ⟪j u, j (A v)⟫_ℂ)
    (hf : ∀ u, ∃ U : Submodule ℂ M, FiniteDimensional ℂ U ∧ u ∈ U ∧ ∀ w ∈ U, A w ∈ U)
    (v : M) : ∃ (s : Finset ℝ) (f : ℝ → M), v = ∑ r ∈ s, f r ∧
      ∀ r, A (f r) = (r : ℂ) • f r := by
  let : NormedAddCommGroup M := NormedAddCommGroup.induced M H j hi
  let : InnerProductSpace ℂ M := InnerProductSpace.induced j
  have h : IsDiag A := ⟨hs, hf⟩
  obtain ⟨s, _, he⟩ := exists_finset_sum_proj h v
  exact ⟨s, fun r => proj h r v, he, fun r => apply_proj h r v⟩

private theorem surjective_of_stable {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A : Module.End ℂ M) (hi : Injective A)
    (hf : ∀ u, ∃ U : Submodule ℂ M, FiniteDimensional ℂ U ∧ u ∈ U ∧ ∀ w ∈ U, A w ∈ U) :
    Surjective A := by
  intro v
  obtain ⟨U, hfin, hv, hU⟩ := hf v
  have hinj : Injective (A.restrict hU) := fun _ _ he => Subtype.ext (hi (congrArg Subtype.val he))
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨v, hv⟩
  exact ⟨u, congrArg Subtype.val hu⟩

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)
  [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure] (hP : IsMinimalParabolicPair P)
  [CompactSpace (R.coverMaximalCompact p)] [SecondCountableTopology (R.coverMaximalCompact p)]
local notation "K" => R.coverMaximalCompact p
local notation "W" => d.inducing.Space
local notation "H" => Lp W 2 ν
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "j" => R.coverCompactFiniteInclusion p hp π
local notation "c" => d.frobeniusCompactTest ν μ
local notation "L" => d.rayleighTest ν μ
local notation "T" => d.rayleighNormal ν μ hP
local notation "σ" => R.coverCompactFiniteKAction p hp π
private local instance : InnerProductSpace ℝ π.Space := InnerProductSpace.rclikeToReal ℂ _

variable {n : ℕ} {Y : Module.Basis (Fin n) ℝ R.lieAlgebra} {s : Fin n → ℝ}
local notation "S" => R.coverRayleighSystem p hp π Y
local notation "Δ" => R.coverRayleighLaplacian p hp π Y

include hP in
theorem rayleighTest_injective : Injective L := by
  intro u v he
  have h : c u = c v := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) ν he
  apply d.frobeniusCompactFinite_injective ν μ hP
  apply Subtype.ext
  apply Subtype.ext
  funext k
  change (d.frobeniusCompactFinite ν μ hP u).val k = (d.frobeniusCompactFinite ν μ hP v).val k
  rw [d.frobeniusCompactFinite_apply, d.frobeniusCompactFinite_apply,
    ← d.frobeniusCompactTest_apply ν μ u, ← d.frobeniusCompactTest_apply ν μ v, h]

omit [CompactSpace (R.coverMaximalCompact p)] [SecondCountableTopology (R.coverMaximalCompact p)] in
theorem rayleighNormal_compact (k : K) (w : V) : T (σ k w) = σ k (T w) := by
  simp only [rayleighNormal, LinearMap.comp_apply, d.frobeniusCompactFinite_compact,
    d.frobeniusAdjoint_compact]

theorem inner_rayleighNormal_real (v : V) : ⟪j (T v), j v⟫_ℝ = ‖L v‖ ^ 2 := by
  rw [real_inner_eq_re_inner ℂ, d.inner_rayleighNormal]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) (L v)

omit [MeasurableSpace E] [BorelSpace E] [CompactSpace (R.coverMaximalCompact p)]
    [SecondCountableTopology (R.coverMaximalCompact p)] in
private theorem inner_laplacian (u v : V) : ⟪j (Δ u), j v⟫_ℂ = ⟪j u, j (Δ v)⟫_ℂ := by
  simp only [coverRayleighLaplacian, LinearMap.sum_apply, Module.End.mul_apply,
    map_sum, sum_inner, inner_sum, R.inner_coverRayleighOp]

include ν μ hP in
omit [CompactSpace (R.coverMaximalCompact p)] [SecondCountableTopology (R.coverMaximalCompact p)] in
theorem hasEigenExpansion_coverRayleighSystem (hR : R.IsInnerType)
    (hY : InfinitesimalBound.IsAdapted Y s) : (S).HasEigenExpansion := by
  intro v
  have hi : Injective j := Subtype.val_injective.comp Subtype.val_injective
  have hf (w : V) : ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ w ∈ U ∧ ∀ x ∈ U, Δ x ∈ U := by
    obtain ⟨U, hU, hw, _, hΔ, _⟩ := exists_coverRayleighLaplacian_stable ν μ hR hP hY 0
      (by intros; simp) w
    exact ⟨U, hU, hw, hΔ⟩
  obtain ⟨I, f, he, hf'⟩ := expansion j hi Δ inner_laplacian hf v
  refine ⟨I, f, he, fun r => ?_⟩
  rw [← R.coverRayleighLaplacian_apply, hf', Complex.coe_smul]

include hP in
theorem laplaceSymmetric_rayleighTest (hR : R.IsInnerType)
    (hY : InfinitesimalBound.IsAdapted Y s) :
    letI := InnerProductSpace.rclikeToReal ℂ H
    (S).LaplaceSymmetric ((L).restrictScalars ℝ) := by
  intro u v
  obtain ⟨_, _, hu, _, _, h⟩ := exists_coverRayleighLaplacian_stable ν μ hR hP hY T
    (d.rayleighNormal_compact ν μ hP) u
  rw [real_inner_eq_re_inner ℂ, real_inner_eq_re_inner ℂ]
  rw [← R.coverRayleighLaplacian_apply, ← R.coverRayleighLaplacian_apply]
  apply congrArg RCLike.re
  change ⟪L (Δ u), L v⟫_ℂ = ⟪L u, L (Δ v)⟫_ℂ
  rw [← d.inner_rayleighNormal ν μ hP, ← d.inner_rayleighNormal ν μ hP, h u hu, inner_laplacian]

variable (Y) in
/-- The two-parameter linear combination whose range tests the weak translates. -/
def rayleighPencil (a t : ℝ) : Module.End ℂ V := (a : ℂ) • Δ + (t : ℂ) • T

local notation "Q" => d.rayleighPencil ν μ hP Y

omit [CompactSpace (R.coverMaximalCompact p)] [SecondCountableTopology (R.coverMaximalCompact p)] in
theorem rayleighPencil_apply (a t : ℝ) (v : V) :
    Q a t v = a • (S).laplace () v + t • T v := by
  change (a : ℂ) • Δ v + (t : ℂ) • T v = _
  rw [← R.coverRayleighLaplacian_apply]
  exact congrArg₂ (· + ·) (Complex.coe_smul a (Δ v)) (Complex.coe_smul t (T v))

private theorem rayleighPencil_injective (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    Injective (Q a t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have he : ⟪(S).incl (Q a t v), (S).incl v⟫_ℝ =
      a * (∑ i, ‖(S).incl ((S).op i () v)‖ ^ 2) + t * ‖L v‖ ^ 2 := by
    have hT : ⟪(S).incl (T v), (S).incl v⟫_ℝ = ‖L v‖ ^ 2 := d.inner_rayleighNormal_real ν μ hP v
    rw [d.rayleighPencil_apply, map_add, map_smul, map_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, hT, real_inner_comm,
      RayleighSystem.laplace_pairing]
  rw [hv, map_zero, inner_zero_left] at he
  have hz : t * ‖L v‖ ^ 2 = 0 :=
    (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      (mul_nonneg ht.le (sq_nonneg _))).mp he.symm |>.2
  apply d.rayleighTest_injective ν μ hP
  rw [map_zero]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left ht.ne'))

theorem rayleighPencil_surjective (hR : R.IsInnerType) (hY : InfinitesimalBound.IsAdapted Y s)
    (a t : ℝ) (ha : 0 < a) (ht : 0 < t) : Surjective (Q a t) := by
  apply surjective_of_stable _ (d.rayleighPencil_injective ν μ hP a t ha ht)
  intro v
  obtain ⟨U, hU, hv, hT, hΔ, _⟩ := exists_coverRayleighLaplacian_stable ν μ hR hP hY T
    (d.rayleighNormal_compact ν μ hP) v
  exact ⟨U, hU, hv, fun w hw => U.add_mem (U.smul_mem (a : ℂ) (hΔ w hw))
    (U.smul_mem (t : ℂ) (hT w hw))⟩

theorem denseRange_rayleighPencil (hR : R.IsInnerType) (hY : InfinitesimalBound.IsAdapted Y s)
    (a t : ℝ) (ha : 0 < a) (ht : 0 < t) :
    DenseRange fun u => (S).incl (a • (S).laplace () u + t • T u) := by
  simp_rw [← d.rayleighPencil_apply ν μ hP]
  have hd : Dense (Set.range j) := R.denseRange_coverCompactFiniteInclusion p hp π ν μ
  apply hd.mono
  rintro _ ⟨v, rfl⟩
  obtain ⟨w, hw⟩ := d.rayleighPencil_surjective ν μ hP hR hY a t ha ht v
  exact ⟨w, congrArg j hw⟩

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
