import Langlands.Representation.Archimedean.CoverRayleighEnergy
import Langlands.Representation.Archimedean.CoverJacquetFrobeniusDerivativeLift

/-! # Compact derivative words in a shifted Laplacian power -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 150000

noncomputable section

open Function Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Set
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R}

local notation "K" => R.coverMaximalCompact p
local notation "V" => (R.coverCompactFinitePart p hp π : Type _)
local notation "D" => R.coverCompactFiniteLieAction p hp π
local notation "σ" => R.coverCompactFiniteKAction p hp π

variable {n : ℕ} {Y : Module.Basis (Fin n) ℝ R.lieAlgebra} {s : Fin n → ℝ}
local notation "Δ" => R.coverRayleighLaplacian p hp π Y
local notation "𝔨" => R.realKAlgebra
local notation "j" => R.coverCompactFiniteInclusion p hp π

/-- The operator acting before a coefficient functional when right derivatives
are taken in the inverse compact orbit. -/
def coverInverseWord (R : RealReductiveGroup 𝔸 G) (p : E →* G) (hp : IsFiniteCentralCover p)
    (π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)) :
    List ↥R.realKAlgebra → Module.End ℂ (R.coverCompactFinitePart p hp π)
  | [] => 1
  | X :: w => coverInverseWord R p hp π w *
      (-R.coverCompactFiniteLieAction p hp π (1 ⊗ₜ[ℝ] (X : R.lieAlgebra)))

local notation "W" => R.coverInverseWord p hp π

private theorem comm_neg_aux {Z : Type*} [Ring Z] (a b : Z) (h : a * b = b * a) :
    Commute a (-b) := Commute.neg_right h

theorem coverRayleighLaplacian_commute (hY : InfinitesimalBound.IsAdapted Y s) (a : K) :
    Commute (σ a) Δ := by
  let k : R.maximalCompact := ⟨p a, a.property⟩
  let F : Fin n → Module.End ℂ V := fun i => D ((1 : ℂ) ⊗ₜ[ℝ] Y i)
  let o : Fin n → Fin n → ℂ := fun b i => R.lieTraceForm (Y b) (R.maximalCompactAdjoint k (Y i))
  have hD (i) : σ a * F i = (∑ b, o b i • F b) * σ a := by
    rw [← dπ_maximalCompactAdjoint_eq_sum D hY.orthonormal k i]
    apply LinearMap.ext
    intro x
    rw [Module.End.mul_apply, Module.End.mul_apply]
    exact R.coverCompactFiniteKAction_lie p hp π a _ x
  have ho : ∀ b c, ∑ i, o b i * o c i = if b = c then 1 else 0 := fun b c => by
    have h := congrArg (fun r : ℝ => (r : ℂ))
      (sum_lieTraceForm_maximalCompactAdjoint hY.orthonormal k b c)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul] at h
    simp only [o]
    rw [h]
    split_ifs <;> simp
  rw [coverRayleighLaplacian_eq_neg_laplacian]
  refine comm_neg_aux (Z := Module.End ℂ V) (σ a) (R.laplacian D Y) ?_
  change σ a * (∑ i, F i * F i) = (∑ i, F i * F i) * σ a
  rw [Finset.mul_sum, Finset.sum_mul]
  calc ∑ i, σ a * (F i * F i)
      = ∑ i, (∑ b, o b i • F b) * (∑ c, o c i • F c) * σ a := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, hD, mul_assoc, hD, ← mul_assoc]
    _ = ∑ i, F i * F i * σ a := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, sum_mul_self_orthogonal F o ho]

private theorem wordSpan_mul {Z : Type*} [Ring Z] [Algebra ℂ Z] {ι : Type*}
    (f : List ι → Z) (A : Z) (X : ι) (h : ∀ w, f w * A = f (X :: w))
    {z : Z} (hz : z ∈ Submodule.span ℂ (range f)) : z * A ∈ Submodule.span ℂ (range f) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    rw [h]
    exact Submodule.subset_span (mem_range_self _)
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hy

private theorem span_succ_aux {Z : Type*} [Ring Z] [Algebra ℂ Z]
    (M : Submodule ℂ Z) (A B : Z) (c : ℂ) (hA : A ∈ M) (hB : A * B ∈ M) :
    A * (c • 1 - B) ∈ M := by
  rw [mul_sub, mul_smul_comm, mul_one]
  exact M.sub_mem (M.smul_mem _ hA) hB

private theorem span_sq_aux {Z : Type*} [Ring Z] [Algebra ℂ Z]
    (M : Submodule ℂ Z) (A B : Z) (h : A * (-B) * (-B) ∈ M) : A * B * B ∈ M := by
  simpa only [mul_neg, neg_mul, neg_neg] using h

variable [MeasurableSpace E] [BorelSpace E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure]

include ν μ in
theorem shiftedPower_mem_coverInverseWord_span (hR : R.IsInnerType)
    (hP : IsMinimalParabolicPair P) (hY : InfinitesimalBound.IsAdapted Y s) (m : ℕ) :
    (1 + Δ) ^ m ∈ Submodule.span ℂ (range W) := by
  let M := Submodule.span ℂ (range W)
  obtain ⟨c, hc⟩ := coverRayleighLaplacian_eq_scalar_sub (hp := hp) (π := π) ν μ hR hP hY
  have he : Δ = c • (1 : Module.End ℂ V) - R.coverRayleighCompactCorrection p hp π Y s :=
    LinearMap.ext hc
  induction m with
  | zero => rw [pow_zero]; exact Submodule.subset_span ⟨[], rfl⟩
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one]
    apply M.add_mem ih
    let A := (1 + Δ) ^ m
    change A * Δ ∈ M
    rw [show A * Δ = A * (c • (1 : Module.End ℂ V) - R.coverRayleighCompactCorrection p hp π Y s) from congrArg (A * ·) he]
    refine span_succ_aux M A _ c ih ?_
    rw [coverRayleighCompactCorrection, Finset.mul_sum]
    refine M.sum_mem fun i _ => ?_
    rcases hY.adapted i with ⟨hi, _⟩ | ⟨_, hi⟩
    · simp [hi]
    rw [mul_smul_comm, ← mul_assoc]
    apply M.smul_mem
    let F := D (1 ⊗ₜ[ℝ] Y i)
    have h (w) : W w * (-F) = W (⟨Y i, hi⟩ :: w) := rfl
    have h' := wordSpan_mul W (-F) ⟨Y i, hi⟩ h (wordSpan_mul W (-F) ⟨Y i, hi⟩ h ih)
    exact span_sq_aux M A F h'

namespace CoverJacquetEigenquotient

variable (d : CoverJacquetEigenquotient R p hp π P)

attribute [local instance 1100] Module.complexToReal NormedSpace.complexToReal

include ν μ in
private theorem hasDerivAt_coefficient (φ : V →ₗ[ℂ] d.inducing.Space) (X : 𝔨) (v : V) :
    HasDerivAt (fun t : ℝ => φ (σ (R.compactOneParameter p X (Multiplicative.ofAdd t)) v))
      (φ (D (1 ⊗ₜ[ℝ] (X : R.lieAlgebra)) v)) 0 := by
  let := R.coverChartedSpace p hp
  let := R.lieGroup_cover p hp ∞
  obtain ⟨U, hfin, hv, hK, _⟩ := exists_coverCompactFinite_block ν μ v
  have hD := (coverCompactFiniteLieAction_graph (1 : Module.End ℂ V)
    (fun _ _ => rfl) U hK X.property hv).1
  have hj : Injective j := Subtype.val_injective.comp Subtype.val_injective
  let e := Submodule.equivMapOfInjective j hj U
  let : FiniteDimensional ℂ (U.map j) := inferInstance
  let : CompleteSpace (U.map j) := FiniteDimensional.complete ℂ (U.map j)
  let L : (U.map j) →ₗ[ℂ] d.inducing.Space := φ.comp (U.subtype.comp e.symm.toLinearMap)
  let B := L.toContinuousLinearMap.comp (U.map j).orthogonalProjectionOnto
  have he (u : V) (hu : u ∈ U) : B (j u) = φ u := by
    let w : U := ⟨u, hu⟩
    change L ((U.map j).orthogonalProjectionOnto (e w : π.Space)) = φ (w : V)
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    change φ (e.symm (e w) : V) = φ (w : V)
    rw [e.symm_apply_apply]
  have hd : HasDerivAt (fun t : ℝ => π.action (R.coverExp p (t • (X : R.lieAlgebra))) (j v))
      (j (D (1 ⊗ₜ[ℝ] (X : R.lieAlgebra)) v)) 0 := by
    rw [R.coverCompactFiniteLieAction_real p hp π]
    simpa only [zero_smul, R.coverExp_zero p hp, map_one, one_apply_eq_self] using
      R.hasDerivAt_coverExp_orbit p hp π.action (j v) X 0 v.val.property
  rw [← he _ hD]
  apply ((B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd).congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only
  rw [← he _ (hK _ v hv)]
  change B (π.action (R.compactOneParameter p X (Multiplicative.ofAdd t) : E) (j v)) = _
  rw [R.coe_compactOneParameter p hp, R.coverOneParameter_apply p hp]
  rfl

variable [CompactSpace (R.coverMaximalCompact p)]

/-- Right differentiation of the inverse compact orbit puts the negative
infinitesimal generators in reverse order before the projection. -/
theorem rightWord_frobeniusCompactTest (hP : IsMinimalParabolicPair P)
    (w : List 𝔨) (v : V) (k : K) :
    R.coverCompactRightWordDerivative p w (d.frobeniusCompactTest ν μ v) k =
      d.projection (W w (σ k⁻¹ v)) := by
  induction w generalizing k with
  | nil => rfl
  | cons X w ih =>
    have hd := R.hasDerivAt_apply_compactRightTranslate p
      (R.hasDerivAt_coverCompactRightWordDerivative p hp _
        (d.isSmoothAlong_frobeniusCompactTest ν μ hP v) X w) k
    refine hd.unique ?_
    have h := hasDerivAt_coefficient ν μ d (d.projection.comp (W w)) (-X) (σ k⁻¹ v)
    have hx : ((-X : 𝔨) : R.lieAlgebra) = -(X : R.lieAlgebra) := rfl
    rw [hx, TensorProduct.tmul_neg, map_neg] at h
    apply h.congr_of_eventuallyEq
    refine Filter.Eventually.of_forall fun t => ?_
    dsimp only
    rw [ih, mul_inv_rev, map_mul, Module.End.mul_apply, ← R.compactOneParameter_neg p hp]
    rfl

end CoverJacquetEigenquotient
end Langlands.RealReductive.RealReductiveGroup
