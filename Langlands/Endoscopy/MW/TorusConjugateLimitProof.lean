import Langlands.Endoscopy.MW.TorusConjugateLimit
import Langlands.Endoscopy.SimultaneousTransfer.StableCompact
import Mathlib.Analysis.Matrix.Normed

/-! # Diagonal bounds for conjugates in a fixed geometric torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Langlands.GroupScheme Matrix
open scoped CategoryTheory.MonObj Matrix.Norms.Operator
namespace Langlands.Endoscopy.MW
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer
open private RegularSlice.diagonal_embedding from Langlands.Endoscopy.SimultaneousTransfer.StableCompact
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section
variable {k : Type u} [NormedField k] {n : Type} [Fintype n] [DecidableEq n]

private theorem norm_diag_conj {A D : Matrix n n k} (X : GL n k)
    (hd : D.IsDiag) (h : A * X.val = X.val * D) : ‖D‖ ≤ ‖A‖ := by
  rw [← hd.diagonal_diag, linfty_opNorm_diagonal, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  have hn : X.val.col i ≠ 0 := by
    rw [← mulVec_single_one]
    intro he
    have h0 := mulVec_injective_of_isUnit X.isUnit (he.trans (mulVec_zero _).symm)
    simpa using congrFun h0 i
  have hv : A *ᵥ X.val.col i = D.diag i • X.val.col i := by
    rw [← col_mul_eq_mulVec_col, h]
    ext j
    change (X.val * D) j i = D.diag i * X.val j i
    exact (congrArg (fun M => (X.val * M) j i) hd.diagonal_diag.symm).trans
      ((mul_diagonal D.diag X.val j i).trans (mul_comm _ _))
  have hle := linfty_opNorm_mulVec A (X.val.col i)
  rw [hv, norm_smul] at hle
  exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hn)

private theorem near_diagonal {V : Set (Matrix n n k)} (hv : V ∈ 𝓝 1) :
    ∀ᶠ A in 𝓝 (1 : Matrix n n k), ∀ D : GL n k, D.val.IsDiag →
      ∀ X : GL n k, A * X.val = X.val * D.val → D.val ∈ V := by
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hv
  filter_upwards [Metric.ball_mem_nhds (1 : Matrix n n k) hε] with A ha
  intro D hd X hx
  apply he
  rw [Metric.mem_ball, dist_eq_norm] at ha ⊢
  exact lt_of_le_of_lt (norm_diag_conj X (hd.sub isDiag_one) (by
    rw [sub_mul, mul_sub, hx, one_mul, mul_one])) ha

private theorem units_near {M : Type*} [Monoid M] [TopologicalSpace M]
    {U : Set Mˣ} (hu : U ∈ 𝓝 1) :
    ∃ V ∈ 𝓝 (1 : M), ∃ W ∈ 𝓝 (1 : M), ∀ D : Mˣ, D.val ∈ V → (D⁻¹).val ∈ W → D ∈ U := by
  rw [Units.isInducing_embedProduct.nhds_eq_comap] at hu
  obtain ⟨s, hs, he⟩ := hu
  change s ∈ 𝓝 ((1 : M), MulOpposite.op ((1 : Mˣ)⁻¹).val) at hs
  rw [inv_one, Units.val_one, nhds_prod_eq] at hs
  obtain ⟨V, hv, W, hw, h⟩ := Filter.mem_prod_iff.mp hs
  exact ⟨V, hv, MulOpposite.op ⁻¹' W, (MulOpposite.continuous_op.tendsto 1) hw,
    fun _ hv' hw' => he (h ⟨hv', hw'⟩)⟩

private theorem near_gl {U : Set (GL n k)} (hu : U ∈ 𝓝 1) :
    ∀ᶠ A in 𝓝 (1 : GL n k), ∀ D : GL n k, D.val.IsDiag → (D⁻¹).val.IsDiag →
      ∀ X : GL n k, X⁻¹ * D * X = A → D ∈ U := by
  obtain ⟨V, hv, W, hw, he⟩ := units_near hu
  have h₁ : Tendsto (fun A : GL n k => A.val) (𝓝 1) (𝓝 1) := Units.continuous_val.tendsto 1
  have h₂ : Tendsto (fun A : GL n k => (A⁻¹).val) (𝓝 1) (𝓝 1) := by
    simpa using (Units.continuous_coe_inv (M := Matrix n n k)).tendsto 1
  filter_upwards [h₁.eventually (near_diagonal hv),
    h₂.eventually (near_diagonal hw)] with A ha hb
  intro D hd hi X hx
  refine he D (ha D hd X⁻¹ ?_) (hb D⁻¹ hi X⁻¹ ?_)
  · exact congrArg Units.val (show A * X⁻¹ = X⁻¹ * D by rw [← hx, mul_inv_cancel_right])
  · exact congrArg Units.val (show A⁻¹ * X⁻¹ = X⁻¹ * D⁻¹ by rw [← hx]; group)

end

theorem torusConjugateLimit : TorusConjugateLimitStatement.{u} := by
  intro k _ _ G _ _ _ T _ i hT hi τ τ' U hu
  have : IsClosedImmersion i.hom.hom.left := hi
  have hι : IsEmbedding (rationalPoints.map i) := isEmbedding_rationalPointMap k i.hom.hom
  obtain ⟨n, R, hR, hd⟩ := RegularSlice.diagonal_embedding (T := T) hT i
  rw [(hR.isEmbedding.comp hι).nhds_eq_comap, Function.comp_apply, map_one, map_one] at hu
  obtain ⟨V, hv, he⟩ := hu
  have ht := hR.continuous.tendsto 1
  rw [map_one] at ht
  filter_upwards [ht.eventually (near_gl hv)] with z hz
  intro t x hx
  apply he
  refine hz (R (rationalPoints.map i t)) (hd t) ?_ (R x) ?_
  · simpa only [map_inv] using hd t⁻¹
  · simpa only [map_mul, map_inv] using congrArg R hx

end Langlands.Endoscopy.MW
