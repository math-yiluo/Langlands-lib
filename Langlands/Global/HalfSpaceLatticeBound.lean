import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-! # Lattice points outside a subspace of half dimension -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Module Set Metric
open scoped InnerProductSpace

namespace Langlands.Global.WeilSiegel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Stretch the given subspace by `s` and its orthogonal complement by `s⁻¹`. -/
def balancedStretch (K : Submodule ℝ E) (s : ℝ) : E →ₗ[ℝ] E :=
  let e := K.prodEquivOfIsCompl _ K.isCompl_orthogonal
  e.toLinearMap ∘ₗ LinearMap.prodMap (s • LinearMap.id) (s⁻¹ • LinearMap.id) ∘ₗ e.symm.toLinearMap

theorem det_balancedStretch {K : Submodule ℝ E} (hK : 2 * finrank ℝ K = finrank ℝ E)
    {s : ℝ} (hs : 0 < s) : (balancedStretch K s).det = 1 := by
  have hd : finrank ℝ Kᗮ = finrank ℝ K := by
    have := K.finrank_add_finrank_orthogonal
    omega
  unfold balancedStretch
  dsimp only
  rw [LinearMap.det_conj,LinearMap.det_prodMap,LinearMap.det_smul,LinearMap.det_smul,
    LinearMap.det_id,LinearMap.det_id,hd,mul_one,mul_one,← mul_pow,mul_inv_cancel₀ hs.ne',one_pow]

theorem balancedStretch_mem {K : Submodule ℝ E} {x : E} (hx : x ∈ K) (s : ℝ) :
    balancedStretch K s x = s • x := by
  let u : K := ⟨x,hx⟩
  change balancedStretch K s u = s • (u : E)
  simp [balancedStretch]

theorem norm_le_balancedStretch (K : Submodule ℝ E) (x : E) {s : ℝ} (hs : 1 ≤ s) :
    ‖x‖ ≤ s * ‖balancedStretch K s x‖ := by
  have hs' := zero_lt_one.trans_le hs
  let e := K.prodEquivOfIsCompl _ K.isCompl_orthogonal
  obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective x
  have he : balancedStretch K s (e (u,v)) = s • (u : E) + s⁻¹ • (v : E) := by
    change e (LinearMap.prodMap (s • LinearMap.id) (s⁻¹ • LinearMap.id) (e.symm (e (u,v)))) = _
    rw [e.symm_apply_apply]
    rfl
  have huv : ⟪(u : E), (v : E)⟫_ℝ = 0 := (K.mem_orthogonal _).mp v.property _ u.property
  rw [← Real.norm_of_nonneg hs'.le,← norm_smul,Real.norm_of_nonneg hs'.le,he,smul_add,smul_inv_smul₀ hs'.ne',smul_smul]
  change ‖(u : E) + (v : E)‖ ≤ _
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),sq,sq,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ huv,
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (show ⟪(s*s) • (u : E),(v : E)⟫_ℝ = 0 by rw [real_inner_smul_left,huv,mul_zero]),
    ← sq,← sq,← sq,norm_smul, Real.norm_of_nonneg (mul_nonneg hs'.le hs'.le)]
  exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _)
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hs hs)) 2) _

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
    {L : AddSubgroup E} [Countable L] {F : Set E}

theorem exists_lattice_ball_det_one (fund : IsAddFundamentalDomain L F μ)
    {R : ℝ} (hR : μ F * 2 ^ finrank ℝ E < μ (ball (0 : E) R))
    (g : E →ₗ[ℝ] E) (hg : |g.det| = 1) : ∃ x : L, x ≠ 0 ∧ ‖g x‖ < R := by
  have hn : g.det ≠ 0 := abs_ne_zero.mp (hg.trans_ne one_ne_zero)
  have h : μ F * 2 ^ finrank ℝ E < μ (g ⁻¹' ball (0 : E) R) := by
    rw [addHaar_preimage_linearMap μ hn,abs_inv,hg,inv_one,ENNReal.ofReal_one,one_mul]
    exact hR
  have hneg : ∀ x ∈ g ⁻¹' ball (0 : E) R, -x ∈ g ⁻¹' ball (0 : E) R := by
    intro x hx
    simpa using hx
  obtain ⟨x,hx,hgx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure fund hneg
    ((convex_ball (0 : E) R).linear_preimage g) h
  exact ⟨x,hx,by simpa using hgx⟩

/-- If all nonzero lattice vectors have transformed length at least `R/s`,
there is a transformed vector outside `K` of length less than `s R`. -/
theorem exists_lattice_outside_half (fund : IsAddFundamentalDomain L F μ)
    {R : ℝ} (hR : μ F * 2 ^ finrank ℝ E < μ (ball (0 : E) R))
    (g : E →ₗ[ℝ] E) (hg : |g.det| = 1) {s : ℝ} (hs : 1 ≤ s)
    (hm : ∀ x : L, x ≠ 0 → R ≤ s * ‖g x‖)
    (K : Submodule ℝ E) (hK : 2 * finrank ℝ K = finrank ℝ E) :
    ∃ x : L, g x ∉ K ∧ ‖g x‖ < s * R := by
  have hs' := zero_lt_one.trans_le hs
  have hd : |(balancedStretch K s ∘ₗ g).det| = 1 := by
    rw [LinearMap.det_comp,det_balancedStretch hK hs',one_mul,hg]
  obtain ⟨x,hx,hy⟩ := exists_lattice_ball_det_one fund hR _ hd
  rw [LinearMap.comp_apply] at hy
  refine ⟨x,?_,(norm_le_balancedStretch K _ hs).trans_lt (mul_lt_mul_of_pos_left hy hs')⟩
  intro hk
  rw [balancedStretch_mem hk,norm_smul, Real.norm_of_nonneg hs'.le] at hy
  exact hy.not_ge (hm x hx)

/-- A shortest transformed vector and a second vector outside any prescribed
half-dimensional space depending on the first have reciprocal size bounds. -/
theorem exists_lattice_reciprocal_pair [DiscreteTopology L] (fund : IsAddFundamentalDomain L F μ)
    {R : ℝ} (hR : μ F * 2 ^ finrank ℝ E < μ (ball (0 : E) R))
    (g : E ≃ₗ[ℝ] E) (hg : |g.toLinearMap.det| = 1)
    (K : L → Submodule ℝ E) (hK : ∀ x : L, x ≠ 0 → 2 * finrank ℝ (K x) = finrank ℝ E) :
    ∃ (s : ℝ) (x y : L), 1 ≤ s ∧ x ≠ 0 ∧ g y ∉ K x ∧ s * ‖g x‖ = R ∧ ‖g y‖ < s * R := by
  obtain ⟨z,hz,hz'⟩ := exists_lattice_ball_det_one fund hR _ hg
  let S := (fun x : L => g x) '' {x : L | x ≠ 0}
  have hL : IsClosed (L : Set E) := AddSubgroup.isClosed_of_discreteTopology
  have hS : IsClosed S := g.toContinuousLinearEquiv.toHomeomorph.isClosedMap.comp
    hL.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_discrete _)
  obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := hS.exists_infDist_eq_dist ⟨_,z,hz,rfl⟩ 0
  have hmin (u : L) (hu : u ≠ 0) : ‖g x‖ ≤ ‖g u‖ := by
    have hi := infDist_le_dist_of_mem (x := (0 : E)) (s := S) (y := g u) ⟨u,hu,rfl⟩
    simpa [he] using hi
  have hx' : 0 < ‖g x‖ := norm_pos_iff.mpr (g.map_ne_zero_iff.mpr
    (show (x : E) ≠ 0 from fun e => hx (Subtype.ext e)))
  let s := R / ‖g x‖
  have hs : 1 ≤ s := (one_le_div hx').mpr ((hmin z hz).trans hz'.le)
  have hsq : s * ‖g x‖ = R := div_mul_cancel₀ _ hx'.ne'
  obtain ⟨y,hy,hy'⟩ := exists_lattice_outside_half fund hR _ hg hs
    (fun u hu => hsq.ge.trans (mul_le_mul_of_nonneg_left (hmin u hu) (zero_le_one.trans hs)))
    (K x) (hK x hx)
  exact ⟨s,x,y,hs,hx,hy,hsq,hy'⟩

end Langlands.Global.WeilSiegel
