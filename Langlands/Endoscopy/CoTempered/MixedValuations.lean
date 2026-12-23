import Langlands.Endoscopy.CoTempered.FullRegion
import Langlands.Endoscopy.CoTempered.MixedInversions
import Langlands.Endoscopy.GenericIntertwining.UnramifiedTwist

/-! # Mixed induction series from the valuation coordinates on a Levi -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel
open scoped NNReal

universe g r
variable {b : ℕ+} {k : ℕ}

abbrev Index (b : ℕ+) (k : ℕ) := Sum (Fin b.val) (Fin k)

/-- Valuations for the moving copies and the residual standard blocks.
The list of norms controls the space of unramified twists. -/
structure Valuations (M : Type g) [Group M] [TopologicalSpace M] (b : ℕ+) (k : ℕ) where
  q : ℝ
  positive : 0 < q
  rank : ℕ
  ν : Fin rank → (M →* ℝ≥0ˣ)
  continuous : ∀ i, Continuous (ν i)
  H : M →* _root_.Multiplicative (Index b k → ℤ)
  trivial : ∀ m ∈ commonNormKernel ν, H m = 1

namespace Valuations
variable {M : Type g} [Group M] [TopologicalSpace M] (D : Valuations M b k)

private theorem trivial_on_kernel (p : Parameters b k) :
    commonNormKernel D.ν ≤ (unramifiedCharacter D.H D.q p).ker := by
  intro m hm
  have h : D.H m = 1 := D.trivial m hm
  change unramifiedCharacter D.H D.q p m = 1
  apply Units.ext
  simp [unramifiedCharacter, h]

variable [NonarchimedeanGroup M] [WeaklyLocallyCompactSpace M]

/-- The valuation exponential as an actual continuous unramified character. -/
def twist (p : Parameters b k) : unramifiedCharacters D.ν :=
  ⟨⟨unramifiedCharacter D.H D.q p, Weil.continuous_of_open_kernel _
    (Subgroup.isOpen_mono (D.trivial_on_kernel p)
      (commonNormKernelTopology M _ D.ν D.continuous).1)⟩, D.trivial_on_kernel p⟩

theorem twist_val (p : Parameters b k) (m : M) :
    ((D.twist p).val m : ℂ) = Complex.exp
      (-(∑ i, p i * ((D.H m).toAdd i : ℂ)) * (Real.log D.q : ℂ)) := rfl

theorem entire (m : M) : AnalyticOnNhd ℂ (fun p => ((D.twist p).val m : ℂ)) Set.univ := by
  simp only [twist_val]
  intro p _
  apply AnalyticAt.cexp
  apply AnalyticAt.mul _ analyticAt_const
  apply AnalyticAt.neg
  apply Finset.analyticAt_fun_sum
  intro i _
  exact ((ContinuousLinearMap.proj i : Parameters b k →L[ℂ] ℂ).analyticAt p).mul analyticAt_const

theorem twist_zero : D.twist 0 = 1 := by
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro m
  apply Units.ext
  simp [twist_val]

theorem twist_add (p p' : Parameters b k) : D.twist (p + p') = D.twist p * D.twist p' := by
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro m
  apply Units.ext
  change ((D.twist (p + p')).val m : ℂ) = ((D.twist p).val m : ℂ) * ((D.twist p').val m : ℂ)
  simp only [twist_val, Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add, Complex.exp_add]

theorem twist_ray (p shift : Parameters b k) (j : ℕ) :
    D.twist (j • p + shift) = D.twist p ^ j * D.twist shift := by
  rw [twist_add]
  congr 1
  induction j with
  | zero => rw [zero_smul, twist_zero, pow_zero]
  | succ j ih => rw [succ_nsmul, twist_add, ih, pow_succ]

theorem include_ray {I : Type*} {ν : I → (M →* ℝ≥0ˣ)}
    (h : commonNormKernel ν ≤ commonNormKernel D.ν)
    (p shift : Parameters b k) (j : ℕ) :
    NormList.includeChar h (D.twist (j • p + shift)) =
      NormList.includeChar h (D.twist p) ^ j * NormList.includeChar h (D.twist shift) := by
  let f : unramifiedCharacters D.ν →* unramifiedCharacters ν :=
    ⟨⟨NormList.includeChar h, rfl⟩, fun _ _ => rfl⟩
  change f _ = f _ ^ j * f _
  rw [twist_ray, map_mul, map_pow]

theorem twist_norm (p : Parameters b k) (m : M) :
    ‖((D.twist p).val m : ℂ)‖ = D.q ^ (-(∑ i, (p i).re * ((D.H m).toAdd i : ℝ))) := by
  rw [twist_val, Complex.norm_exp, Real.rpow_def_of_pos D.positive]
  rw [Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.ofReal_re,
    Complex.neg_re, Complex.re_sum, mul_comm]
  simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero]

end Valuations

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G}
  (P : Parabolic G) (hP : IsClosed (P.P : Set G)) (hM : IsClosed (P.M : Set G))
  (proj : Continuous P.split.projection) (compact : IsCompact (K : Set G))
  (iwasawa : ∀ g : G, ∃ p : P.P, ∃ k : K, g = (p : G) * (k : G))
  (π : SmoothRep.{0,g,r} ℂ P.M) (D : Valuations P.M b k)

/-- The mixed family on the specified normalized parabolic induction. -/
def Valuations.series : Series.{g,r,0} (Parameters b k) K := by
  let := hM.locallyCompactSpace
  exact ⟨P, hP, proj, compact, iwasawa, π, D.rank, D.ν, D.continuous, D.twist⟩

theorem Valuations.entireTwists : (D.series P hP hM proj compact iwasawa π).EntireTwists := by
  let := hM.locallyCompactSpace
  exact D.entire

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
