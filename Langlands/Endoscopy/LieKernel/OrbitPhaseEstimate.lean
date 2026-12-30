import Langlands.Endoscopy.LieKernel.OrbitPhaseEquations
import Langlands.Endoscopy.Weighted.CommutingLattice
import Langlands.GroupScheme.Lie.AdjointTangentBracket
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # A lower bound for the derivative of an orbital phase -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.OrbitPhase

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.Lie Weighted
open Weighted.RationalLie Weighted.CommutingPerturbation MvPolynomial
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 9000

section Norm

/-- On a compact set a polynomial in an ideal is bounded in norm by a constant
multiple of any simultaneous bound for the generators. -/
theorem ideal_bound {k J : Type*} [NormedField k] {S : Set (MvPolynomial J k)}
    {p : MvPolynomial J k} (hp : p ∈ Ideal.span S) {K : Set (J → k)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ K, ∀ b : ℝ, 0 ≤ b → (∀ q ∈ S, ‖aeval t q‖ ≤ b) →
      ‖aeval t p‖ ≤ C * b := by
  induction hp using Submodule.span_induction with
  | mem p h => exact ⟨1, zero_le_one, fun t _ b _ hb => by simpa using hb p h⟩
  | zero => exact ⟨0, le_rfl, by simp⟩
  | add p q _ _ hp hq =>
    obtain ⟨a, ha, hp⟩ := hp
    obtain ⟨d, hd, hq⟩ := hq
    refine ⟨a + d, add_nonneg ha hd, fun t ht b hb h => ?_⟩
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hp t ht b hb h) (hq t ht b hb h))
  | smul p q _ hq =>
    obtain ⟨a, ha⟩ := hK.exists_bound_of_continuousOn (MvPolynomial.continuous_eval p).continuousOn
    obtain ⟨d, hd, hq⟩ := hq
    refine ⟨max 0 a * d, mul_nonneg (le_max_left _ _) hd, fun t ht b hb h => ?_⟩
    rw [smul_eq_mul, map_mul, norm_mul, mul_assoc]
    exact mul_le_mul ((ha t ht).trans (le_max_right _ _)) (hq t ht b hb h) (norm_nonneg _)
      (le_max_left _ _)

/-- Divide by a coordinate of maximal norm, provided the original norm is above one. -/
theorem normalize {k : Type*} [NormedField k] {d : ℕ} (w : Fin d → k) (hw : 1 < ‖w‖) :
    ∃ t : k, ‖t‖ ≤ 1 ∧ ‖t‖ * ‖w‖ = 1 ∧ ‖t • w‖ ≤ 1 ∧ ∃ i, (t • w) i = 1 := by
  obtain ⟨j, hj⟩ : ∃ j, 1 < ‖w j‖ := by
    by_contra! hh
    exact hw.not_ge ((pi_norm_le_iff_of_nonneg zero_le_one).2 hh)
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => ‖w k‖)
    ⟨j, Finset.mem_univ j⟩
  have he : ‖w‖ = ‖w i‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => hi k (Finset.mem_univ k))
    (norm_le_pi_norm w i)
  rw [he] at hw
  have h0 := zero_lt_one.trans hw
  have ht : ‖(w i)⁻¹‖ * ‖w‖ = 1 := by rw [norm_inv, he, inv_mul_cancel₀ h0.ne']
  refine ⟨(w i)⁻¹, by rw [norm_inv]; exact inv_le_one_of_one_le₀ hw.le, ht,
    by rw [norm_smul, ht], i, ?_⟩
  exact inv_mul_cancel₀ (norm_pos_iff.mp h0)

end Norm

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d n : ℕ} (c : FiniteCoordinates G d) (ρ : MatrixRepresentation G (Fin n))

local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
local notation "E" => coordinateEquiv c F

omit [CharZero F] [LocallyOfFiniteType G.X.hom] in
/-- Evaluating the normalized equations on a pair of conjugate vectors. -/
theorem equations_bound {z w v : Space G} {t : Fin 4 × Fin d → F}
    (ht : blockVector c t 0 = z) (hw : blockVector c t 1 = w) (hv : blockVector c t 3 = v)
    (hn : ∃ i, E w i = 1) (hp : tangentCoefficients ρ w = tangentCoefficients ρ v) :
    ∀ p ∈ equations c ρ, ‖aeval t p‖ ≤ ‖E ⁅z,w⁆‖ + ‖E v‖ := by
  rintro p (((he | ⟨i,rfl⟩) | ⟨i,rfl⟩) | ⟨i,rfl⟩)
  · rw [Set.mem_singleton_iff] at he
    rw [he, pairPolynomials_eval, hw]
    obtain ⟨i, hi⟩ := hn
    have hz : ∏ j, (1 - E w j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    change ‖∏ j, (1 - E w j)‖ ≤ _
    rw [hz, norm_zero]
    positivity
  · rw [pairPolynomials_eval, ht, hw]
    exact (norm_le_pi_norm (E ⁅z,w⁆) i).trans (le_add_of_nonneg_right (norm_nonneg _))
  · rw [pairPolynomials_eval, hw, hv]
    change ‖tangentCoefficients ρ w i - tangentCoefficients ρ v i‖ ≤ _
    rw [hp, sub_self, norm_zero]
    positivity
  · rw [aeval_X, ← blockVector_coord c t 3 i, hv]
    exact (norm_le_pi_norm (E v) i).trans (le_add_of_nonneg_left (norm_nonneg _))

omit [CharZero F] in
/-- An orbital vector either has controlled size or has a large commutator
with the regular vector `z`, with loss at most a power of its discriminant. -/
theorem commutator_bound (hG : IsConnectedReductive G) (Y L : Set (Space G))
    (hY : IsCompact Y) (hL : IsCompact L) :
    ∃ (C : ℝ) (m : ℕ), 1 ≤ C ∧ ∀ z ∈ L, Regular G z → ∀ y ∈ Y, ∀ g : rationalPoints G,
      min 1 (‖lieDiscriminant F z‖ ^ m) * ‖E (g • y)‖ ≤ C * (1 + ‖E ⁅z,g • y⁆‖) := by
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have he : Continuous (E) := IsModuleTopology.continuous_of_linearMap (E).toLinearMap
  obtain ⟨A, hA⟩ := hY.exists_bound_of_continuousOn he.continuousOn
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn he.continuousOn
  by_cases h : ∃ x, Regular G x
  case neg => exact ⟨1, 0, le_rfl, fun z _ hz => (h ⟨z,hz⟩).elim⟩
  obtain ⟨x, _, T, i, hi, _⟩ := h
  have : IsAffineHom T.toGrp.X.hom := hi.2.1.isAffineHom
  obtain ⟨N, σ, hσ⟩ := affineLinearEmbeddingStatement F G inferInstance inferInstance
  have : IsClosedImmersion σ.hom.hom.left := hσ
  have hσi : Function.Injective (σ.kernelDifferential (AlgebraicClosure F)) :=
    kernelDifferential_injective σ (Over.mono_of_mono_left _)
  obtain ⟨m, hm⟩ := exists_power_mem c σ hi hσi
  let M := max 1 (max A B)
  have hM : 1 ≤ M := le_max_left _ _
  have hM0 := zero_le_one.trans hM
  obtain ⟨D, hD, hbound⟩ := ideal_bound hm
    (isCompact_closedBall (0 : Fin 4 × Fin d → F) M)
  refine ⟨max 1 (D * M), m, le_max_left _ _, fun z hz hreg y hy g => ?_⟩
  let w := g • y
  let b := ‖E ⁅z,w⁆‖
  have hb : 0 ≤ b := norm_nonneg _
  have h1 : 1 ≤ max 1 (D * M) * (1 + b) :=
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_add_of_nonneg_right hb)
  have hsmall := min_le_left (1 : ℝ) (‖lieDiscriminant F z‖ ^ m)
  by_cases hw : ‖E w‖ ≤ 1
  · exact (mul_le_of_le_one_left (norm_nonneg _) hsmall).trans (hw.trans h1)
  obtain ⟨a, ha, ha1, haw, hn⟩ := normalize (E w) (not_le.mp hw)
  let u : Fin 4 → Space G := ![z, a • w, 0, a • y]
  let t : Fin 4 × Fin d → F := fun j => E (u j.1) j.2
  have ht (j : Fin 4) : blockVector c t j = u j := (E).symm_apply_apply _
  have htM : t ∈ Metric.closedBall 0 M := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hM0).mpr ?_
    rintro ⟨j,k⟩
    refine (norm_le_pi_norm (E (u j)) k).trans ?_
    fin_cases j
    · exact (hB z hz).trans ((le_max_right A B).trans (le_max_right _ _))
    · change ‖E (a • w)‖ ≤ M
      rw [map_smul]
      exact haw.trans hM
    · change ‖E 0‖ ≤ M
      rwa [map_zero, norm_zero]
    · change ‖E (a • y)‖ ≤ M
      rw [map_smul, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans
        ((hA y hy).trans ((le_max_left A B).trans (le_max_right _ _)))
  have hp : tangentCoefficients σ (a • w) = tangentCoefficients σ (a • y) := by
    rw [show a • w = g • (a • y) from ((conjugation G g).map_smul a y).symm]
    exact tangentCoefficients_smul σ g _
  have heq := equations_bound c σ (z := z) (w := a • w) (v := a • y)
    (ht 0) (ht 1) (ht 3) (by rw [map_smul]; exact hn) hp
  have hest := hbound t htM _ (add_nonneg (norm_nonneg _) (norm_nonneg _)) heq
  have h0 : blockVector c t 0 = z := ht 0
  rw [map_pow, rankPolynomial_eval, h0, charpoly_adjoint, norm_pow, lie_smul,
    map_smul, map_smul, norm_smul, norm_smul, ← mul_add] at hest
  have hdet : ‖lieDiscriminant F z‖ =
      ‖(LieAlgebra.ad F (Space G) z).charpoly.coeff (Lie.dimension T.toGrp)‖ := by
    rw [lieDiscriminant_eq_signed_coeff, rank_eq hi hreg.2, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
  have hyM : ‖E y‖ ≤ M := (hA y hy).trans ((le_max_left A B).trans (le_max_right _ _))
  calc
    _ ≤ ‖lieDiscriminant F z‖ ^ m * ‖E w‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    _ ≤ D * (‖a‖ * (b + ‖E y‖)) * ‖E w‖ := by
      rw [hdet]
      exact mul_le_mul_of_nonneg_right hest (norm_nonneg _)
    _ = D * (b + ‖E y‖) * (‖a‖ * ‖E w‖) := by ring
    _ ≤ D * (M * b + M) := by
      rw [ha1, mul_one]
      exact mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hb hM) hyM) hD
    _ = D * M * (1 + b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end Local
end Langlands.Endoscopy.LieKernel.OrbitPhase
