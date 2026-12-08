import Langlands.Covering.KazhdanPatterson.KPComplexJacquetFirstOrder
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesCompactWords
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCurve

/-!
# Word derivatives on `U(r)`, uniformly in the parameter

For the principal series of `kpComplexCharacterFamily k s` with `‖s‖ ≤ R`, every word derivative
on `U(r)` is bounded by a constant, independent of `s` in this ball, times finitely many word
derivatives along skew-Hermitian directions; and those depend only on the restriction to `U(r)`.
See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.SeminormBound

open Langlands.Archimedean Langlands.GeneralLinear Matrix
open Langlands.NormalizedIntertwining.Archimedean (iteratedRightDerivative
  contMDiff_iteratedRightDerivative)
open Langlands.NormalizedIntertwining.Archimedean.CompactWords

variable {r : ℕ}

local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "G" => Langlands.GeneralLinear r ℂ

/-! ### Derivatives along `U(r)` see only the restriction to `U(r)` -/

theorem rightDerivative_eqOn_unitary {f g : G → ℂ}
    (hf : ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ f) (hg : ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ g)
    (heq : Set.EqOn f g (unitaryCompact ℂ r)) {X : M} (hX : Xᴴ = -X) :
    Set.EqOn (rightDerivative (matrixModel ℂ r) X f) (rightDerivative (matrixModel ℂ r) X g)
      (unitaryCompact ℂ r) := by
  intro κ hκ
  rw [NormalizedIntertwining.Archimedean.rightDerivative_eq_deriv hf,
    NormalizedIntertwining.Archimedean.rightDerivative_eq_deriv hg]
  congr 1
  funext u
  exact heq (mul_mem hκ (NormalizedIntertwining.Archimedean.expCurve_mem_unitaryCompact hX u))

theorem iteratedRightDerivative_eqOn_unitary {f g : G → ℂ}
    (hf : ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ f) (hg : ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ g)
    (heq : Set.EqOn f g (unitaryCompact ℂ r)) :
    ∀ D : List M, (∀ X ∈ D, Xᴴ = -X) →
      Set.EqOn (iteratedRightDerivative ℂ D f) (iteratedRightDerivative ℂ D g)
        (unitaryCompact ℂ r)
  | [], _ => heq
  | X :: D, hD => rightDerivative_eqOn_unitary (contMDiff_iteratedRightDerivative hf D)
      (contMDiff_iteratedRightDerivative hg D)
      (iteratedRightDerivative_eqOn_unitary hf hg heq D fun Y hY => hD Y (List.mem_cons_of_mem X hY))
      (hD X List.mem_cons_self)

/-! ### The first-order bound, uniformly in the parameter -/

theorem norm_charDeriv_le (k : Fin r → ℤ) (s : Fin r → ℂ) (U : M) :
    ‖charDeriv k s U‖ ≤ ∑ i : Fin r, ‖U i i‖ * (2 * (‖s‖ + ‖((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ)‖) +
      ‖(k i : ℂ)‖) := by
  unfold charDeriv
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hs : ‖s i‖ ≤ ‖s‖ := norm_le_pi_norm s i
  have hre : |(U i i).re| ≤ ‖U i i‖ := Complex.abs_re_le_norm _
  have him : |(U i i).im| ≤ ‖U i i‖ := Complex.abs_im_le_norm _
  calc ‖2 * ((U i i).re : ℂ) * (s i + (((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ))) +
        Complex.I * (k i : ℂ) * ((U i i).im : ℂ)‖
      ≤ 2 * |(U i i).re| * (‖s i‖ + ‖((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ)‖) +
          ‖(k i : ℂ)‖ * |(U i i).im| := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          simp only [Complex.norm_ofNat]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
        · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖U i i‖ * (2 * (‖s‖ + ‖((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ)‖) + ‖(k i : ℂ)‖) := by
        nlinarith [norm_nonneg (s i), norm_nonneg (((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ)),
          norm_nonneg ((k i : ℂ)), abs_nonneg (U i i).re, abs_nonneg (U i i).im]

/-- A right derivative on `U(r)` is bounded by the value and the compact-direction derivatives,
uniformly for parameters in a ball. -/
theorem exists_first_order_bound_uniform (k : Fin r → ℤ) (R : ℝ) (X : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Fin r → ℂ, ‖s‖ ≤ R →
      ∀ h ∈ principalSeries ℂ r (kpComplexCharacterFamily k s), ∀ κ ∈ unitaryCompact ℂ r,
        ‖rightDerivative (matrixModel ℂ r) X h κ‖ ≤
          C * (‖h κ‖ + ∑ a, ‖rightDerivative (matrixModel ℂ r) (compactDirection ℂ r a) h κ‖) := by
  classical
  let Zf : G → M := fun g => (g : M) * X * (g : M)ᴴ
  let Wf : G → M := fun g => (g : M)ᴴ * skewPart (Zf g) * (g : M)
  have hW : ∀ g, Wf g ∈ compactSubmodule ℂ r := by
    intro g
    change (Wf g)ᴴ = -Wf g
    simp only [Wf, conjTranspose_mul, conjTranspose_conjTranspose, skewPart_conjTranspose,
      Matrix.mul_neg, Matrix.neg_mul, mul_assoc]
  let coord : Fin (Module.finrank ℝ (compactSubmodule ℂ r)) → G → ℝ :=
    fun a g => (compactBasis ℂ r).coord a ⟨Wf g, hW g⟩
  have hval : Continuous fun g : G => (g : M) := Units.continuous_val
  have hZ : Continuous Zf := (hval.mul continuous_const).mul hval.matrix_conjTranspose
  have hWc : Continuous Wf :=
    (hval.matrix_conjTranspose.mul (continuous_skewPart.comp hZ)).mul hval
  have hcoord : ∀ a, Continuous (coord a) := fun a =>
    (LinearMap.continuous_of_finiteDimensional ((compactBasis ℂ r).coord a)).comp
      (hWc.subtype_mk hW)
  let cst : Fin r → ℝ := fun i =>
    2 * (max R 0 + ‖((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ)‖) + ‖(k i : ℂ)‖
  let q : G → ℝ := fun g => (∑ i : Fin r, ‖upperPart (Zf g) i i‖ * cst i) + ∑ a, |coord a g|
  have hq : Continuous q := by
    refine (continuous_finsetSum _ fun i _ => ?_).add
      (continuous_finsetSum _ fun a _ => (hcoord a).abs)
    exact (((continuous_apply i).comp ((continuous_apply i).comp
      (continuous_upperPart.comp hZ))).norm).mul continuous_const
  obtain ⟨C₀, hC₀⟩ := isCompact_unitaryCompact.exists_bound_of_continuousOn hq.continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun s hsR h hh κ hκ => ?_⟩
  have hqk : q κ ≤ max C₀ 0 := (le_abs_self _).trans ((hC₀ κ hκ).trans (le_max_left _ _))
  have hku : (κ : M) * (κ : M)ᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp hκ
  have hku' : (κ : M)ᴴ * (κ : M) = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp hκ
  have hsplit : (κ : M) * X = upperPart (Zf κ) * κ + κ * Wf κ := by
    have h1 : (κ : M) * Wf κ = skewPart (Zf κ) * κ := by
      simp only [Wf, ← mul_assoc, hku, one_mul]
    rw [h1, ← add_mul, upperPart_add_skewPart]
    simp only [Zf, mul_assoc, hku', mul_one]
  have hup : fderiv ℝ (unitsExtension h) (κ : M) (upperPart (Zf κ) * κ) =
      charDeriv k s (upperPart (Zf κ)) * h κ :=
    fderiv_upper_mul_eq hh _ (fun i j hij => upperPart_apply_of_lt (Zf κ) hij) κ
  have hskew : fderiv ℝ (unitsExtension h) (κ : M) (κ * Wf κ) =
      ∑ a, (coord a κ : ℂ) * rightDerivative (matrixModel ℂ r) (compactDirection ℂ r a) h κ := by
    rw [← rightDerivative_eq_fderiv hh.1 (Wf κ) κ]
    have hsum : Wf κ = ∑ a, coord a κ • compactDirection ℂ r a := by
      have := congrArg Subtype.val ((compactBasis ℂ r).sum_repr ⟨Wf κ, hW κ⟩)
      rw [Submodule.coe_sum] at this
      calc Wf κ = ((⟨Wf κ, hW κ⟩ : compactSubmodule ℂ r) : M) := rfl
        _ = _ := this.symm
        _ = _ := by
          simp only [Submodule.coe_smul, coord, compactDirection, Module.Basis.coord_apply]
    rw [hsum, rightDerivative_sum_smul]
    simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul]
  rw [rightDerivative_eq_fderiv hh.1, hsplit, map_add, hup, hskew]
  have hcd : ‖charDeriv k s (upperPart (Zf κ))‖ ≤ max C₀ 0 := by
    refine (norm_charDeriv_le k s _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun a _ => abs_nonneg _)).trans hqk))
    exact mul_le_mul_of_nonneg_left (by simp only [cst]; linarith [le_max_left R 0]) (norm_nonneg _)
  have hc2 : ∀ a, |coord a κ| ≤ max C₀ 0 := fun a =>
    ((Finset.single_le_sum (fun b _ => abs_nonneg (coord b κ)) (Finset.mem_univ a)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ =>
        mul_nonneg (norm_nonneg _) (by
          have := le_max_right R 0; simp only [cst]; positivity)))).trans hqk
  calc ‖charDeriv k s (upperPart (Zf κ)) * h κ + ∑ a, (coord a κ : ℂ) *
        rightDerivative (matrixModel ℂ r) (compactDirection ℂ r a) h κ‖
      ≤ ‖charDeriv k s (upperPart (Zf κ))‖ * ‖h κ‖ + ∑ a, |coord a κ| *
          ‖rightDerivative (matrixModel ℂ r) (compactDirection ℂ r a) h κ‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ max C₀ 0 * ‖h κ‖ + ∑ a, max C₀ 0 *
          ‖rightDerivative (matrixModel ℂ r) (compactDirection ℂ r a) h κ‖ := by
        refine add_le_add (mul_le_mul_of_nonneg_right hcd (norm_nonneg _))
          (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (hc2 a) (norm_nonneg _))
    _ = max C₀ 0 * (‖h κ‖ + ∑ a,
          ‖rightDerivative (matrixModel ℂ r) (compactDirection ℂ r a) h κ‖) := by
        rw [mul_add, Finset.mul_sum]

/-! ### Words, uniformly in the parameter -/

/-- For every word of real matrix directions there are finitely many words of skew-Hermitian
directions, including the empty word, and a constant bounding the word derivative on `U(r)` of
every principal-series function of a parameter in the ball of radius `R` by the supremum on
`U(r)` of those compact word derivatives. -/
theorem exists_compactWordBound_uniform (k : Fin r → ℤ) (R : ℝ) (Xs : List M) :
    ∃ (S : Finset (List M)) (C : ℝ), [] ∈ S ∧ 0 ≤ C ∧ (∀ D ∈ S, ∀ X ∈ D, Xᴴ = -X) ∧
      ∀ s : Fin r → ℂ, ‖s‖ ≤ R →
      ∀ h ∈ principalSeries ℂ r (kpComplexCharacterFamily k s), ∀ B : ℝ,
        (∀ D ∈ S, ∀ κ ∈ unitaryCompact ℂ r, ‖iteratedRightDerivative ℂ D h κ‖ ≤ B) →
          ∀ κ ∈ unitaryCompact ℂ r, ‖iteratedRightDerivative ℂ Xs h κ‖ ≤ C * B := by
  classical
  suffices H : ∀ n : ℕ, ∀ Xs : List M, Xs.length ≤ n →
      ∃ (S : Finset (List M)) (C : ℝ), [] ∈ S ∧ 0 ≤ C ∧ (∀ D ∈ S, ∀ X ∈ D, Xᴴ = -X) ∧
        ∀ s : Fin r → ℂ, ‖s‖ ≤ R →
        ∀ h ∈ principalSeries ℂ r (kpComplexCharacterFamily k s), ∀ B : ℝ,
          (∀ D ∈ S, ∀ κ ∈ unitaryCompact ℂ r, ‖iteratedRightDerivative ℂ D h κ‖ ≤ B) →
            ∀ κ ∈ unitaryCompact ℂ r, ‖iteratedRightDerivative ℂ Xs h κ‖ ≤ C * B from
    H _ Xs le_rfl
  have hnil : ∃ (S : Finset (List M)) (C : ℝ), [] ∈ S ∧ 0 ≤ C ∧
      (∀ D ∈ S, ∀ X ∈ D, Xᴴ = -X) ∧
      ∀ s : Fin r → ℂ, ‖s‖ ≤ R →
      ∀ h ∈ principalSeries ℂ r (kpComplexCharacterFamily k s), ∀ B : ℝ,
        (∀ D ∈ S, ∀ κ ∈ unitaryCompact ℂ r, ‖iteratedRightDerivative ℂ D h κ‖ ≤ B) →
          ∀ κ ∈ unitaryCompact ℂ r, ‖iteratedRightDerivative ℂ [] h κ‖ ≤ C * B := by
    refine ⟨{[]}, 1, Finset.mem_singleton_self _, zero_le_one, ?_, ?_⟩
    · intro D hD X hX
      rw [Finset.mem_singleton] at hD
      subst hD
      simp at hX
    · intro s _ h _ B hB κ hκ
      rw [one_mul]
      exact hB [] (Finset.mem_singleton_self _) κ hκ
  intro n
  induction n with
  | zero =>
    intro Xs hXs
    rw [Nat.le_zero, List.length_eq_zero_iff] at hXs
    subst hXs
    exact hnil
  | succ n ih =>
    intro Xs hXs
    rcases Xs with _ | ⟨X, Xs⟩
    · exact hnil
    · have hlen : Xs.length ≤ n := Nat.le_of_succ_le_succ hXs
      obtain ⟨S₀, C₀, hS₀nil, hC₀, hS₀, hb₀⟩ := ih Xs hlen
      have hset : ∀ (a : Fin (Module.finrank ℝ (compactSubmodule ℂ r))) (i : Fin Xs.length),
          (Xs.set i (compactDirection ℂ r a * Xs.get i - Xs.get i * compactDirection ℂ r a)).length
            ≤ n := fun a i => by rw [List.length_set]; exact hlen
      choose S₁ C₁ hS₁nil hC₁ hS₁ hb₁ using fun a i => ih _ (hset a i)
      obtain ⟨C₂, hC₂, hfirst⟩ := exists_first_order_bound_uniform k R X
      let S : Finset (List M) := S₀ ∪ Finset.univ.biUnion (fun a =>
        S₀.image (fun D => D ++ [compactDirection ℂ r a])) ∪
          Finset.univ.biUnion (fun a => Finset.univ.biUnion (fun i => S₁ a i))
      refine ⟨S, C₂ * (C₀ + ∑ a, (C₀ + ∑ i, C₁ a i)),
        Finset.mem_union_left _ (Finset.mem_union_left _ hS₀nil), ?_, ?_, ?_⟩
      · exact mul_nonneg hC₂ (add_nonneg hC₀ (Finset.sum_nonneg fun a _ =>
          add_nonneg hC₀ (Finset.sum_nonneg fun i _ => hC₁ a i)))
      · intro D hD Y hY
        simp only [S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image] at hD
        rcases hD with (hD | ⟨a, D', hD', rfl⟩) | ⟨a, i, hD⟩
        · exact hS₀ D hD Y hY
        · rw [List.mem_append, List.mem_singleton] at hY
          rcases hY with hY | rfl
          · exact hS₀ D' hD' Y hY
          · exact compactDirection_conjTranspose a
        · exact hS₁ a i D hD Y hY
      · intro s hs h hh B hB κ hκ
        have hB₀ : ∀ D ∈ S₀, ∀ κ ∈ unitaryCompact ℂ r,
            ‖iteratedRightDerivative ℂ D h κ‖ ≤ B := fun D hD =>
          hB D (Finset.mem_union_left _ (Finset.mem_union_left _ hD))
        have hBa : ∀ a, ∀ D ∈ S₀, ∀ κ ∈ unitaryCompact ℂ r,
            ‖iteratedRightDerivative ℂ D
              (rightDerivative (matrixModel ℂ r) (compactDirection ℂ r a) h) κ‖ ≤ B := by
          intro a D hD κ hκ
          rw [← iteratedRightDerivative_append_singleton]
          refine hB _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)) κ hκ
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
          exact ⟨a, D, hD, rfl⟩
        have hBi : ∀ a i, ∀ D ∈ S₁ a i, ∀ κ ∈ unitaryCompact ℂ r,
            ‖iteratedRightDerivative ℂ D h κ‖ ≤ B := by
          intro a i D hD κ hκ
          refine hB _ (Finset.mem_union_right _ ?_) κ hκ
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨a, i, hD⟩
        have hmem := iteratedRightDerivative_mem_principalSeries hh Xs
        have hterm : ∀ a, ‖rightDerivative (matrixModel ℂ r) (compactDirection ℂ r a)
            (iteratedRightDerivative ℂ Xs h) κ‖ ≤ (C₀ + ∑ i, C₁ a i) * B := by
          intro a
          rw [← iteratedRightDerivative_cons, iteratedRightDerivative_cons_eq hh.1, Pi.add_apply,
            Finset.sum_apply, add_mul, Finset.sum_mul]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · exact hb₀ s hs _ (rightDerivative_mem_principalSeries _ hh _) B (hBa a) κ hκ
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            exact hb₁ a i s hs h hh B (hBi a i) κ hκ
        rw [iteratedRightDerivative_cons]
        refine (hfirst s hs _ hmem κ hκ).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hC₂
        rw [add_mul, Finset.sum_mul]
        exact add_le_add (hb₀ s hs h hh B hB₀ κ hκ) (Finset.sum_le_sum fun a _ => hterm a)

end Langlands.KazhdanPatterson.SeminormBound
