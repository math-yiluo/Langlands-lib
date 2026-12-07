import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformInduced

/-!
# A compact-finiteness criterion for archimedean induction

Smoothness, finiteness of the compact orbit span and covariance suffice for membership
in the normalized induced module of compact-finite functions.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open LeviTensor

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}
variable {π : Blocks F B} {s : Fin B.length → ℂ}

private abbrev compactTranslateSpan (f : Langlands.GeneralLinear N F → ℂ) :=
  Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : _) f)

private theorem rightTranslation_covariant {f : Langlands.GeneralLinear N F → ℂ}
    (hf : f ∈ covariantFunctions π s) (k : Langlands.GeneralLinear N F) :
    Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k f ∈
      covariantFunctions π s := by
  refine ⟨fun u hu g => ?_, fun g => ?_⟩
  · change f (u * g * k) = f (g * k)
    rw [mul_assoc, hf.1 u hu]
  · rw [← slice_mul_right]
    exact hf.2 (g * k)

private theorem rightDerivative_compactFinite {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hfin : FiniteDimensional ℂ (compactTranslateSpan f)) (X : Matrix (Fin N) (Fin N) F) :
    FiniteDimensional ℂ (compactTranslateSpan (rightDerivative (matrixModel F N) X f)) := by
  have hsm : ∀ g ∈ compactTranslateSpan f, ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ g := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨k, rfl⟩ := hg
      exact hf.comp contMDiff_mul_right
    | zero => exact contMDiff_const
    | add _ _ _ _ hg hh => exact hg.add hh
    | smul c _ _ hg => exact contMDiff_const_mul_fun hg c
  have hK : ∀ k ∈ unitaryCompact F N, ∀ g ∈ compactTranslateSpan f,
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k g ∈
        compactTranslateSpan f := by
    intro k hk g hg
    refine (Submodule.span_le.mpr ?_ : compactTranslateSpan f ≤
      (compactTranslateSpan f).comap (Whittaker.rightTranslation ℂ _ k)) hg
    rintro _ ⟨k', rfl⟩
    change (Whittaker.rightTranslation ℂ _ k)
        ((Whittaker.rightTranslation ℂ _ (k' : Langlands.GeneralLinear N F)) f) ∈
      compactTranslateSpan f
    rw [← Module.End.mul_apply, ← map_mul]
    let a : unitaryCompact F N := ⟨k, hk⟩
    exact Submodule.subset_span (Set.mem_range_self (a * k'))
  have hmem : f ∈ compactTranslateSpan f := Submodule.subset_span ⟨1, by simp⟩
  exact (mem_kFiniteVectors_iff _ _ _).mp
    (rightDerivative_mem_kFiniteVectors _ _ hsm hK ⟨hmem, hfin⟩ X)

private theorem slice_rightDerivative_parabolic_mem {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) (hcov : f ∈ covariantFunctions π s)
    {Z : Matrix (Fin N) (Fin N) F} (hZ : Z.BlockTriangular B.coordinateBlock) :
    slice B s (rightDerivative (matrixModel F N) Z f) 1 ∈ leviProduct π := by
  obtain ⟨c, hc⟩ := exists_hasDerivAt_inducingCharacter s hZ
  choose D hD using fun i =>
    exists_linear_rightDerivative (π i).space (π i).smooth (diagBlock B Z i)
  let φ := slice B s f 1
  have hφ : φ ∈ leviSpan (fun i => (π i).space) := hcov.2 1
  have hcoord (i : Fin B.length) : coordApply i (D i) φ ∈ leviProduct π := by
    rw [leviProduct_eq_leviSpan]
    refine (Submodule.span_le.mpr ?_ : leviSpan (fun j => (π j).space) ≤
      (leviSpan (fun j => (π j).space)).comap (coordApply i (D i))) hφ
    rintro _ ⟨v, rfl⟩
    change coordApply i (D i) (prodFun fun j => (v j : _ → ℂ)) ∈
      leviSpan (fun j => (π j).space)
    rw [coordApply_prodFun]
    refine prodFun_mem_leviSpan fun j => ?_
    by_cases hj : j = i
    · subst j
      rw [Function.update_self, hD i _ (v i).2]
      exact (π i).derivative _ _ (v i).2
    · rw [Function.update_of_ne hj]
      exact (v j).2
  have hslice : slice B s (rightDerivative (matrixModel F N) Z f) 1 =
      c • φ + ∑ i, coordApply i (D i) φ := by
    funext m
    have hcurve : (fun t => f (B.leviEmbedding F m * expCurve F Z t)) =
        fun t => inducingCharacter B s (m * leviExpCurve B hZ t) *
          φ (m * leviExpCurve B hZ t) := by
      funext t
      let p : B.parabolic F := ⟨expCurve F Z t, expCurve_mem_parabolic B hZ t⟩
      change f ((B.leviInParabolic F m * p : B.parabolic F) : Langlands.GeneralLinear N F) = _
      rw [apply_parabolic_of_invariant hcov.1, map_mul, BlockShape.leviProjection_section]
      exact apply_leviEmbedding_eq s f _
    have hder := hasDerivAt_apply_mul_expCurve hf (B.leviEmbedding F m) Z 0
    rw [hcurve, expCurve_zero, mul_one] at hder
    have heq := hder.unique
      (hasDerivAt_inducingCharacter_mul s (fun i => (π i).smooth) hZ hD hφ m hc)
    simp only [slice, mul_one]
    rw [heq, ← mul_assoc, inv_mul_cancel₀ (PrincipalSeries.inducingCharacter_ne_zero s m), one_mul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [hslice]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.sum_mem _ fun i _ => hcoord i)

private theorem slice_rightDerivative_one_mem {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hcov : f ∈ covariantFunctions π s)
    (hfin : FiniteDimensional ℂ (compactTranslateSpan f)) (X : Matrix (Fin N) (Fin N) F) :
    slice B s (rightDerivative (matrixModel F N) X f) 1 ∈ leviProduct π := by
  let Y := compactPart B X
  have hY : Y.conjTranspose = -Y := by
    simpa only [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose] using
      compactPart_mem_skewAdjoint B X
  have hle : compactTranslateSpan f ≤ covariantFunctions π s := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact rightTranslation_covariant hcov k
  have hYcov : rightDerivative (matrixModel F N) Y f ∈ covariantFunctions π s :=
    hle (hasDerivAt_linear_translate hf (V := compactTranslateSpan f) Y
      (fun t => Submodule.subset_span ⟨⟨expCurve F Y t, expCurve_mem_unitaryCompact hY t⟩, rfl⟩)).1
  have heq : X = (X - Y) + Y := (sub_add_cancel X Y).symm
  rw [heq, rightDerivative_add_left, ← sliceLinear_apply, map_add]
  exact Submodule.add_mem _
    (slice_rightDerivative_parabolic_mem hf hcov (blockTriangular_sub_compactPart B X)) (hYcov.2 1)

private theorem rightDerivative_covariant {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f) (hcov : f ∈ covariantFunctions π s)
    (hfin : FiniteDimensional ℂ (compactTranslateSpan f)) (X : Matrix (Fin N) (Fin N) F) :
    rightDerivative (matrixModel F N) X f ∈ covariantFunctions π s := by
  have hU : ∀ u ∈ B.unipotentSubgroup F, ∀ g,
      rightDerivative (matrixModel F N) X f (u * g) =
        rightDerivative (matrixModel F N) X f g :=
    fun u hu => rightDerivative_invariant hf (hcov.1 u hu) X
  refine ⟨hU, fun x => ?_⟩
  obtain ⟨u, m, k, rfl⟩ := exists_unipotent_mul_levi_mul_compact (B := B) x
  rw [slice_unipotent_levi_mul s hU u.2]
  refine Submodule.smul_mem _ _ (leviProduct_mul_right ?_ m)
  rw [slice_eq_slice_rightTranslation, rightTranslation_rightDerivative hf]
  have hk := rightTranslation_mem_kFiniteFunctions (covariantFunctions π s)
    (unitaryCompact F N) (fun k _ f hf => rightTranslation_covariant hf k)
    ⟨hcov, hfin⟩ k.2
  exact slice_rightDerivative_one_mem (hf.comp contMDiff_mul_right) hk.1 hk.2 _

/-- A smooth function with a finite-dimensional span of compact translates belongs to
`I(π, s)_K` if its compact translates are left unipotent-invariant and have their
Levi slices in `π₁ ⊗ ⋯ ⊗ πᵣ`. -/
def CompactTranslateCriterion (π : Blocks F B) (s : Fin B.length → ℂ) : Prop :=
  ∀ ⦃f : Langlands.GeneralLinear N F → ℂ⦄,
    ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f →
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) (k : _) f)) →
    (∀ k ∈ unitaryCompact F N, Whittaker.rightTranslation ℂ _ k f ∈ covariantFunctions π s) →
    f ∈ inducedKFinite π s

theorem mem_inducedKFinite_of_compactTranslates : CompactTranslateCriterion π s := by
  intro f hf hfin hcov
  have hcov₀ : f ∈ covariantFunctions π s := by simpa using hcov 1 (one_mem _)
  refine ⟨⟨hf, fun Xs => ?_⟩, hfin⟩
  suffices ∀ Xs : List (Matrix (Fin N) (Fin N) F),
      let g := iteratedRightDerivative F Xs f
      ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ g ∧
        g ∈ covariantFunctions π s ∧ FiniteDimensional ℂ (compactTranslateSpan g) from (this Xs).2.1
  intro Xs
  induction Xs with
  | nil => exact ⟨hf, hcov₀, hfin⟩
  | cons X Xs ih =>
    exact ⟨contMDiff_rightDerivative ih.1 X, rightDerivative_covariant ih.1 ih.2.1 ih.2.2 X,
      rightDerivative_compactFinite ih.1 ih.2.2 X⟩

end Langlands.NormalizedIntertwining.Archimedean
