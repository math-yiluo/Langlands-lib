import Langlands.Analysis.SkewExponential
import Langlands.Analysis.ExponentialCurve
import Langlands.Representation.RealReductive.LieAlgebra
import Langlands.Geometry.Manifold.LinearLieGroup.Basic

/-!
# The local group law for the exponentials of a skew series on `𝔤`

Let `R` be a linear real reductive group with Lie algebra `𝔤 ⊆ 𝔸`, and `S` a skew series on
`𝔤` (`Langlands.Analysis.OperatorExp.SkewSeries`) whose bracket is the commutator of `𝔸`. Its
isometries `U Z`, defined for `R_S ‖Z‖ < 1`, satisfy the group law of `exp` near `0`
(`exists_localLaw`): there is `δ > 0` such that `U X ∘ U Y = U Z` whenever
`‖X‖, ‖Y‖, ‖Z‖ < δ` and `exp Z = exp X exp Y` in `𝔸`.

The proof follows the curve `μ(s) = log (exp X exp (s Y))`, `s ∈ [0, 1]`, where `log` is the
local inverse of `exp` near `1` (`Langlands.LinearLieGroup.expPartialHomeomorph`); `μ(s)` lies
in `𝔤` by the closed-subgroup theorem (`RealReductiveGroup.isExpLieAlgebra`). Differentiating
`exp (μ s) = exp X exp (s Y)` identifies the correction term of the derivative of the
exponential series along `μ` with `Y` (`OperatorExp.psi_eq_of_exp_eq`), and
`SkewSeries.U_comp_of_curve` gives `U X ∘ U Y = U (μ 1)`.
-/

noncomputable section

set_option autoImplicit false

open scoped Topology
open NormedSpace Filter Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

namespace Langlands.RealReductive

namespace LocalGroupLaw

open RealReductiveGroup Langlands.Analysis Langlands.Analysis.OperatorExp

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- Near `(0, 0)`, `exp X exp Y` lies in the domain of the local logarithm, with small
logarithm. -/
theorem exists_delta_log {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ X Y : 𝔸, ‖X‖ < δ → ‖Y‖ < δ →
    NormedSpace.exp X * NormedSpace.exp Y ∈ (expPartialHomeomorph 𝔸).target ∧
      ‖(expPartialHomeomorph 𝔸).symm (NormedSpace.exp X * NormedSpace.exp Y)‖ < ε := by
  set e := expPartialHomeomorph 𝔸
  have hf : Continuous fun p : 𝔸 × 𝔸 => NormedSpace.exp p.1 * NormedSpace.exp p.2 :=
    ((contDiff_exp 𝔸 (n := 0)).continuous.comp continuous_fst).mul
      ((contDiff_exp 𝔸 (n := 0)).continuous.comp continuous_snd)
  have h1 : (fun p : 𝔸 × 𝔸 => NormedSpace.exp p.1 * NormedSpace.exp p.2) ((0 : 𝔸), (0 : 𝔸)) =
      1 := by
    simp
  have hT : ∀ᶠ p in 𝓝 ((0 : 𝔸), (0 : 𝔸)), NormedSpace.exp p.1 * NormedSpace.exp p.2 ∈ e.target :=
    (hf.tendsto' _ _ h1).eventually
      (e.open_target.mem_nhds (one_mem_expPartialHomeomorph_target 𝔸))
  have hg : Tendsto (fun p : 𝔸 × 𝔸 => e.symm (NormedSpace.exp p.1 * NormedSpace.exp p.2))
      (𝓝 ((0 : 𝔸), (0 : 𝔸))) (𝓝 0) := by
    have := (e.continuousAt_symm (one_mem_expPartialHomeomorph_target 𝔸)).tendsto.comp
      (hf.tendsto' _ _ h1)
    rwa [expPartialHomeomorph_symm_one] at this
  obtain ⟨δ, hδ, hsub⟩ :=
    Metric.eventually_nhds_iff.mp (hT.and (hg.eventually (Metric.ball_mem_nhds 0 hε)))
  refine ⟨δ, hδ, fun X Y hX hY => ?_⟩
  have h := hsub (y := (X, Y)) (by
    rw [Prod.dist_eq, dist_zero_right, dist_zero_right]
    exact max_lt hX hY)
  exact ⟨h.1, by simpa using h.2⟩

/-- For `X, Y ∈ 𝔤` near `0`, the logarithm of `exp X exp Y` is small and lies in `𝔤`. -/
theorem exists_delta_log_mem {ε : ℝ} (hε : 0 < ε) : ∃ ε' > 0, ε' ≤ ε ∧
    Metric.ball (0 : 𝔸) ε' ⊆ (expPartialHomeomorph 𝔸).source ∧ ∃ δ > 0, δ ≤ ε' ∧
    ∀ X Y : 𝔸, X ∈ R.lieAlgebra → Y ∈ R.lieAlgebra → ‖X‖ < δ → ‖Y‖ < δ →
      NormedSpace.exp X * NormedSpace.exp Y ∈ (expPartialHomeomorph 𝔸).target ∧
      ‖(expPartialHomeomorph 𝔸).symm (NormedSpace.exp X * NormedSpace.exp Y)‖ < ε' ∧
      (expPartialHomeomorph 𝔸).symm (NormedSpace.exp X * NormedSpace.exp Y) ∈ R.lieAlgebra := by
  set e := expPartialHomeomorph 𝔸
  obtain ⟨U, hUo, hU0, hUs, hUmem⟩ := R.isExpLieAlgebra.exists_nhds
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUo 0 hU0
  set ε' := min r ε
  have hε' : 0 < ε' := lt_min hr hε
  obtain ⟨δ₁, hδ₁, hlog⟩ := exists_delta_log (𝔸 := 𝔸) hε'
  refine ⟨ε', hε', min_le_right _ _,
    fun Z hZ => hUs (hrU (Metric.ball_subset_ball (min_le_left _ _) hZ)), min δ₁ ε',
    lt_min hδ₁ hε', min_le_right _ _, fun X Y hX hY hXn hYn => ?_⟩
  obtain ⟨hT, hn⟩ := hlog X Y (hXn.trans_le (min_le_left _ _)) (hYn.trans_le (min_le_left _ _))
  refine ⟨hT, hn, ?_⟩
  set Z := e.symm (NormedSpace.exp X * NormedSpace.exp Y)
  have hZU : Z ∈ U := hrU (by
    rw [Metric.mem_ball, dist_zero_right]
    exact hn.trans_le (min_le_left _ _))
  refine hUmem Z hZU ?_
  have hX' := R.isExpLieAlgebra.expUnit_mem X hX
  have hY' := R.isExpLieAlgebra.expUnit_mem Y hY
  have heq : expUnit 𝔸 Z = expUnit 𝔸 X * expUnit 𝔸 Y := by
    ext
    rw [coe_expUnit, Units.val_mul, coe_expUnit, coe_expUnit]
    exact e.right_inv hT
  rw [heq]
  exact R.toUnits.range.mul_mem hX' hY'

variable {V : Type w} [AddCommGroup V] [Module ℂ V] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The local group law.** For a skew series on `𝔤` whose bracket is the commutator, there is
`δ > 0` with `U X ∘ U Y = U Z` whenever `‖X‖, ‖Y‖, ‖Z‖ < δ` and `exp Z = exp X exp Y`. -/
theorem exists_localLaw (S : SkewSeries R.lieAlgebra V H)
    (hbr : ∀ X Y : R.lieAlgebra, ((S.br X Y : R.lieAlgebra) : 𝔸) = (X : 𝔸) * Y - Y * X) :
    ∃ δ > 0, ∀ X Y Z : R.lieAlgebra, ‖X‖ < δ → ‖Y‖ < δ → ‖Z‖ < δ →
      NormedSpace.exp (Z : 𝔸) = NormedSpace.exp (X : 𝔸) * NormedSpace.exp (Y : 𝔸) →
        ∀ x : H, S.U X (S.U Y x) = S.U Z x := by
  set e := expPartialHomeomorph 𝔸
  have hRS := S.R_pos
  obtain ⟨ε', hε', hε'le, hball, δ, hδ, hδε', hlog⟩ :=
    exists_delta_log_mem R (ε := 1 / (2 * S.R)) (by positivity)
  refine ⟨min δ (1 / (2 * S.R)), lt_min hδ (by positivity), fun X Y Z hX hY hZ hexp x => ?_⟩
  have hXδ : ‖X‖ < δ := hX.trans_le (min_le_left _ _)
  have hYδ : ‖Y‖ < δ := hY.trans_le (min_le_left _ _)
  have hZδ : ‖Z‖ < δ := hZ.trans_le (min_le_left _ _)
  have hRY : S.R * ‖Y‖ * 1 < 1 := by
    have := hY.trans_le (min_le_right _ _)
    rw [mul_one]
    calc S.R * ‖Y‖ < S.R * (1 / (2 * S.R)) := mul_lt_mul_of_pos_left this hRS
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  set P := subspaceProj R.lieAlgebra.toSubmodule
  set j : R.lieAlgebra →L[ℝ] 𝔸 := R.lieAlgebra.toSubmodule.subtypeL
  have hj : Function.Injective j := Subtype.val_injective
  -- the curve `s ↦ log (exp X exp (s Y))`
  let γ : ℝ → 𝔸 := fun s => NormedSpace.exp (X : 𝔸) * NormedSpace.exp (s • (Y : 𝔸))
  let μ : ℝ → R.lieAlgebra := fun s => P (e.symm (γ s))
  have hnear : ∀ s : ℝ, ‖s • (Y : 𝔸)‖ < δ →
      γ s ∈ e.target ∧ ‖e.symm (γ s)‖ < ε' ∧ e.symm (γ s) ∈ R.lieAlgebra := fun s hs =>
    hlog X (s • (Y : 𝔸)) X.2 (R.lieAlgebra.smul_mem s Y.2) hXδ hs
  have hopen : IsOpen {s : ℝ | ‖s • (Y : 𝔸)‖ < δ} :=
    isOpen_lt (continuous_id.smul continuous_const).norm continuous_const
  have hIcc : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖s • (Y : 𝔸)‖ < δ := fun s hs => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖(Y : 𝔸)‖ ≤ 1 * ‖(Y : 𝔸)‖ :=
          mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
      _ < δ := by rw [one_mul]; exact hYδ
  have hμcoe : ∀ s : ℝ, ‖s • (Y : 𝔸)‖ < δ → (μ s : 𝔸) = e.symm (γ s) := fun s hs =>
    subspaceProj_of_mem (hnear s hs).2.2
  have hγ : ∀ s : ℝ,
      HasDerivAt γ (NormedSpace.exp (X : 𝔸) * (NormedSpace.exp (s • (Y : 𝔸)) * (Y : 𝔸))) s :=
    fun s => (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Y : 𝔸) s).const_mul _
  have hdiff : ∀ s : ℝ, ‖s • (Y : 𝔸)‖ < δ → DifferentiableAt ℝ μ s := by
    intro s hs
    have hT := (hnear s hs).1
    have hsymm : DifferentiableAt ℝ e.symm (γ s) :=
      ((contDiffOn_expPartialHomeomorph_symm 𝔸 (n := 1)).contDiffAt
        (e.open_target.mem_nhds hT)).differentiableAt one_ne_zero
    exact P.differentiableAt.comp s (hsymm.comp s (hγ s).differentiableAt)
  have hμ : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt μ (deriv μ s) s := fun s hs =>
    (hdiff s (hIcc s hs)).hasDerivAt
  have hμ0 : μ 0 = X := by
    have hXs : (X : 𝔸) ∈ e.source := hball (by
      rw [Metric.mem_ball, dist_zero_right]
      exact hXδ.trans_le hδε')
    apply Subtype.ext
    rw [hμcoe 0 (by simpa using hδ)]
    simp only [γ, zero_smul, exp_zero, mul_one]
    exact e.left_inv hXs
  have hμR : ∀ s ∈ Set.Icc (0 : ℝ) 1, S.R * ‖μ s‖ < 1 := by
    intro s hs
    have h1 : ‖μ s‖ < 1 / (2 * S.R) := by
      change ‖(μ s : 𝔸)‖ < _
      rw [hμcoe s (hIcc s hs)]
      exact ((hnear s (hIcc s hs)).2.1).trans_le hε'le
    calc S.R * ‖μ s‖ < S.R * (1 / (2 * S.R)) := mul_lt_mul_of_pos_left h1 hRS
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hψ : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      psi (LinearMap.toContinuousLinearMap (S.br.flip (μ s))) (deriv μ s) = Y := by
    intro s hs
    refine psi_eq_of_exp_eq j hj S.br hbr (hμ s hs) (a := NormedSpace.exp (X : 𝔸)) ?_
    filter_upwards [hopen.mem_nhds (hIcc s hs)] with s' hs'
    change NormedSpace.exp ((μ s' : 𝔸)) = NormedSpace.exp (X : 𝔸) * NormedSpace.exp (s' • (Y : 𝔸))
    rw [hμcoe s' hs']
    exact e.right_inv (hnear s' hs').1
  have hcurve := S.U_comp_of_curve zero_le_one hRY hμ hμ0 hμR hψ x
  rw [one_smul] at hcurve
  rw [hcurve]
  congr 2
  -- `μ 1 = Z` by injectivity of `exp` near `0`
  apply Subtype.ext
  rw [hμcoe 1 (hIcc 1 ⟨zero_le_one, le_rfl⟩)]
  have hZs : (Z : 𝔸) ∈ e.source := hball (by
    rw [Metric.mem_ball, dist_zero_right]
    exact hZδ.trans_le hδε')
  simp only [γ, one_smul]
  rw [← hexp]
  exact e.left_inv hZs

end LocalGroupLaw

end Langlands.RealReductive
