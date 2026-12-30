import Langlands.Endoscopy.LieKernel.OrbitPhaseEstimate
import Langlands.Endoscopy.LieKernel.WeylCartanFacts
import Langlands.Endoscopy.LieKernel.AmbientExponentialProof
import Langlands.Endoscopy.LieKernel.FourierProof
import Langlands.HarmonicAnalysis.AdditiveCharacterExists

/-! # Small conjugations with prescribed change of orbital phase -/

noncomputable section

open private Langlands.Endoscopy.Weighted.LocalExp.exp_tail_bound from
  Langlands.Endoscopy.Weighted.LocalExponential.SmallBall

namespace Langlands.Endoscopy.LieKernel.OrbitPhase

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.Lie Weighted
open Weighted.RationalLie HarmonicAnalysis Filter _root_.Topology NormedSpace
open CharZeroLocalField Weighted.LocalExp AmbientExponentialProof
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances
open scoped Matrix Matrix.Norms.Elementwise

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 9000

section Coordinates

variable {k : Type*} [NontriviallyNormedField k] {d : ℕ}

/-- The entrywise maximum norm controls the action on vectors. -/
theorem mulVec_bound [IsUltrametricDist k] (M : Matrix (Fin d) (Fin d) k) (x : Fin d → k) :
    ‖M *ᵥ x‖ ≤ ‖M‖ * ‖x‖ := by
  have h := mul_nonneg (norm_nonneg M) (norm_nonneg x)
  refine (pi_norm_le_iff_of_nonneg h).mpr fun i => ?_
  rw [Matrix.mulVec, dotProduct]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm M) (norm_le_pi_norm x j)
    (norm_nonneg _) (norm_nonneg _)

variable [CompleteSpace k] {V : Type*} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V]

/-- Bounds in natural coordinates for the pairing and for realizing any fixed
phase as the pairing with a nonzero vector. -/
theorem pairing_bounds (e : V ≃ₗ[k] (Fin d → k)) (B : LinearMap.BilinForm k V)
    (hB : B.Nondegenerate) (a : k) :
    ∃ M : ℝ, 1 ≤ M ∧ (∀ x y, ‖B x y‖ ≤ M * ‖e x‖ * ‖e y‖) ∧
      ∀ w : V, w ≠ 0 → ∃ u : V, B u w = a ∧ ‖e u‖ * ‖e w‖ ≤ M := by
  let D := B.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  let D' : (Fin d → k) →L[k] (Fin d → k) →L[k] k :=
    LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp D)
  let p (i : Fin d) : V := (B.toDual hB).symm ((LinearMap.proj i).comp e.toLinearMap)
  obtain ⟨C, hC⟩ := (Set.finite_range (fun i => e (p i))).isCompact.exists_bound_of_continuousOn
    (f := id) continuous_id.continuousOn
  refine ⟨max 1 (max ‖D'‖ (‖a‖ * C)), le_max_left _ _, ?_, fun w hw => ?_⟩
  · intro x y
    have h : ‖B (e.symm (e x)) (e.symm (e y))‖ ≤ ‖D'‖ * ‖e x‖ * ‖e y‖ :=
      D'.le_opNorm₂ (e x) (e y)
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)) (norm_nonneg _))
  · have hw' : e w ≠ 0 := e.map_ne_zero_iff.mpr hw
    obtain ⟨j,hj⟩ : ∃ j, e w j ≠ 0 := by
      by_contra! hall
      exact hw' (funext hall)
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => ‖e w k‖)
      ⟨j, Finset.mem_univ j⟩
    have he : ‖e w‖ = ‖e w i‖ := le_antisymm
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => hi k (Finset.mem_univ k))
      (norm_le_pi_norm _ i)
    have h0 : e w i ≠ 0 := norm_pos_iff.mp (he ▸ norm_pos_iff.mpr hw')
    refine ⟨(a / e w i) • p i, ?_, ?_⟩
    · have hpi : B (p i) w = e w i := LinearMap.BilinForm.apply_toDual_symm_apply _ _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hpi, div_mul_cancel₀ _ h0]
    · rw [map_smul, norm_smul, norm_div, he, mul_right_comm, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
      exact (mul_le_mul_of_nonneg_left (hC _ (Set.mem_range_self i)) (norm_nonneg _)).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end Coordinates

section Group

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F}

local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
local notation "E" => coordinateEquiv (finiteCoordinates G) F

/-- On a fixed small ball in the Lie algebra one has an isometric conjugation
whose deviation from its linear term is at most quadratic. -/
theorem small_step (hG : IsConnectedReductive G) (P : Kernel G ψ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ u : Space G, ‖E u‖ < 1 / D → ∃ g : rationalPoints G,
      (∀ v : Space G, ‖E (g • v)‖ = ‖E v‖) ∧
      (∀ v : Space G, ‖E (g • v - v)‖ ≤ D * ‖E u‖ * ‖E v‖) ∧
      ∀ v : Space G, ‖E (g • v - v - ⁅u,v⁆)‖ ≤ D * ‖E u‖ ^ 2 * ‖E v‖ := by
  let c := finiteCoordinates G
  let ρ := adjointRepresentation c
  let := local_nonarchimedean F
  let n := Module.finrank F (Space G)
  let := supRing F n
  let := supAlgebra F n
  let : IsUltrametricDist (Matrix (Fin n) (Fin n) F) :=
    Langlands.UltrametricMatrix.isUltrametricDist
  have : @CompleteSpace (Matrix (Fin n) (Fin n) F) (supRing F n).toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → F))
  have : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
  obtain ⟨R, hR, hR1, hRp⟩ := exists_radius F
  have hbd := factorial_bound (norm_nat_lt_one (residue_norm_lt_one F)) hR hR1.le hRp
  obtain ⟨_, ⟨_, U, ho, h0, he, -⟩, -⟩ :=
    ambientExponentialExists G hG P.dg P.dx (FourierProof.testFourier G ψ P).1
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hc : Continuous (E).symm := IsModuleTopology.continuous_of_linearMap (E).symm.toLinearMap
  let A := LinearMap.toContinuousLinearMap ((ρ.kernelDifferential F).comp (E).symm.toLinearMap)
  have hA : ∀ u : Space G, ‖ρ.kernelDifferential F u‖ ≤ ‖A‖ * ‖E u‖ := by
    intro u
    have h : ‖ρ.kernelDifferential F ((E).symm (E u))‖ ≤ ‖A‖ * ‖E u‖ := A.le_opNorm (E u)
    rwa [LinearEquiv.symm_apply_apply] at h
  have hnh : {x | (E).symm x ∈ U ∧ ‖A x‖ < R} ∈ 𝓝 0 := by
    refine Filter.inter_mem ((ho.preimage hc).mem_nhds (by simpa using h0)) ?_
    exact (isOpen_lt A.continuous.norm continuous_const).mem_nhds (by simpa using hR)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hnh
  let D := max 1 (max (1 / r) (max ‖A‖ (‖A‖ ^ 2 / R)))
  have hD : 1 ≤ D := le_max_left _ _
  have hrD : 1 / r ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have haD : ‖A‖ ≤ D := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hqD : ‖A‖ ^ 2 / R ≤ D := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨D, hD, fun u hu => ?_⟩
  have hu' : ‖E u‖ < r := by
    apply hu.trans_le
    rw [div_le_iff₀ (zero_lt_one.trans_le hD), mul_comm]
    exact (div_le_iff₀ hr).mp hrD
  obtain ⟨huU, huR⟩ := hrU (show E u ∈ Metric.ball 0 r by simpa using hu')
  rw [LinearEquiv.symm_apply_apply] at huU
  change ‖ρ.kernelDifferential F ((E).symm (E u))‖ < R at huR
  rw [LinearEquiv.symm_apply_apply] at huR
  obtain ⟨g, hg, -⟩ := he u huU
  let X := ρ.kernelDifferential F u
  let B := (ρ.rationalMatrix g).val
  have hB : B = exp X := matrix_eq_exp hR hR1.le hbd huR hg
  have hlin : ‖B - 1‖ = ‖X‖ := by rw [hB]; exact norm_exp_sub_one hR hR1.le hbd huR
  have hquad : ‖B - 1 - X‖ ≤ D * ‖E u‖ ^ 2 := by
    have h := Langlands.Endoscopy.Weighted.LocalExp.exp_tail_bound hR hR1.le hbd (le_refl ‖X‖)
      (show ‖(0 : Matrix (Fin n) (Fin n) F)‖ ≤ ‖X‖ by simp) huR
    simp only [exp_zero, sub_self, sub_zero] at h
    rw [hB]
    refine h.trans ?_
    calc
      _ = ‖X‖ ^ 2 / R := by ring
      _ ≤ (‖A‖ * ‖E u‖) ^ 2 / R := by gcongr; exact hA u
      _ = (‖A‖ ^ 2 / R) * ‖E u‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hqD (sq_nonneg _)
  have hd (v : Space G) : E (g • v - v) = (B - 1) *ᵥ E v := by
    rw [map_sub, Matrix.sub_mulVec, Matrix.one_mulVec, OrbitMeasuresProof.coord_smul]
  have hmove (v : Space G) : ‖E (g • v - v)‖ ≤ ‖X‖ * ‖E v‖ := by
    rw [hd, ← hlin]
    exact mulVec_bound _ _
  refine ⟨g, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · by_cases hv : v = 0
    · subst v
      rw [show g • (0 : Space G) = 0 from (conjugation G g).map_zero]
    have hlt := (hmove v).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr ((E).map_ne_zero_iff.mpr hv))
      (huR.trans hR1))
    rw [show g • v = (g • v - v) + v by abel, map_add,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]
  · exact (hmove v).trans (mul_le_mul_of_nonneg_right ((hA u).trans
      (mul_le_mul_of_nonneg_right haD (norm_nonneg _))) (norm_nonneg _))
  · have hcoord : E (g • v - v - ⁅u,v⁆) = (B - 1 - X) *ᵥ E v := by
      rw [map_sub, hd, Matrix.sub_mulVec (B - 1) X, WeylCartanFacts.coord_bracket]
    rw [hcoord]
    exact (mulVec_bound _ _).trans (mul_le_mul_of_nonneg_right hquad (norm_nonneg _))

private theorem step_bounds {M ε r W b U : ℝ} (hM : 1 ≤ M) (he : 0 < ε) (he' : ε ≤ 1)
    (hr : 0 < r) (hr' : r ≤ 1) (hW : 0 ≤ W) (hU : 0 ≤ U) (hb : r * W ≤ 1 + b)
    (hA : max 2 (2 * M ^ 3 / ε) < r ^ 2 * W) (hub : U * b ≤ M) :
    U * M ^ 2 < ε * r ∧ U < 1 / M ∧
    M * (M * U ^ 2 * M + M * U * (ε * r)) * W ≤ 4 * M ^ 3 * ε := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hw : 2 < r * W := ((le_max_left _ _).trans_lt hA).trans_le
    (mul_le_mul_of_nonneg_right (show r ^ 2 ≤ r by rw [sq]; exact mul_le_of_le_one_right hr.le hr') hW)
  have hw' : 0 < r * W := by linarith
  have hu : U * (r * W) ≤ 2 * M := by
    calc
      _ ≤ U * (2 * b) := mul_le_mul_of_nonneg_left (by linarith) hU
      _ = 2 * (U * b) := by ring
      _ ≤ _ := by linarith
  have hus : U * M ^ 2 < ε * r := by
    apply lt_of_mul_lt_mul_right _ hw'.le
    calc
      _ = U * (r * W) * M ^ 2 := by ring
      _ ≤ 2 * M * M ^ 2 := mul_le_mul_of_nonneg_right hu (sq_nonneg _)
      _ = 2 * M ^ 3 := by ring
      _ < r ^ 2 * W * ε := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hA)
      _ = _ := by ring
  have hu' : U * M < ε * r := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (by nlinarith) hU) hus
  refine ⟨hus, (lt_div_iff₀ hM0).mpr (hu'.trans_le ((mul_le_of_le_one_left hr.le he').trans hr')), ?_⟩
  calc
    _ = M * (M * U * (U * M) + M * U * (ε * r)) * W := by ring
    _ ≤ M * (M * U * (ε * r) + M * U * (ε * r)) * W := by gcongr
    _ = 2 * M ^ 2 * ε * (U * (r * W)) := by ring
    _ ≤ 2 * M ^ 2 * ε * (2 * M) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1800000 in
/-- If the size of the derivative controls the frequency up to a factor `r`,
at large frequencies there is an isometric conjugation changing the character by
a fixed nontrivial factor throughout the ball of radius `ε * r`. -/
theorem phase_shift (hG : IsConnectedReductive G) (P : Kernel G ψ)
    (L : Set (Space G)) (hL : IsCompact L) :
    ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧ ∀ z ∈ L, Regular G z → ∀ (w : Space G) (r : ℝ),
      0 < r → r ≤ 1 → r * ‖E w‖ ≤ 1 + ‖E ⁅z,w⁆‖ → A < r ^ 2 * ‖E w‖ →
      ∃ g : rationalPoints G, (∀ v : Space G, ‖E (g • v)‖ = ‖E v‖) ∧
        ‖E (g • z - z)‖ ≤ ε * r ∧ ∃ ζ : ℂ, ζ ≠ 1 ∧
          ∀ v : Space G, ‖E (v - z)‖ ≤ ε * r → ψ.complex (P.pairing.form (g • v - v) w) = ζ := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hE : Continuous (E) := IsModuleTopology.continuous_of_linearMap (E).toLinearMap
  obtain ⟨C,hC⟩ := hL.exists_bound_of_continuousOn hE.continuousOn
  obtain ⟨a,ha⟩ : ∃ a : F, ψ.complex a ≠ 1 := by
    by_contra! hall
    exact ψ.complex_ne_one (AddChar.ext _ _ hall)
  obtain ⟨U,hU,h0,hψ⟩ := (IsLocallyConstant.iff_exists_open _).mp
    (isLocallyConstant_of_continuous_addChar ψ.complex ψ.continuous_complex) 0
  obtain ⟨R,hR,hRU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  obtain ⟨N,hN,hpair,hdual⟩ := pairing_bounds (E) P.pairing.form P.pairing.nonsingular a
  obtain ⟨D,hD,hstep⟩ := small_step hG P
  let M := max C (max N D)
  have hCM : C ≤ M := le_max_left _ _
  have hNM : N ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hDM : D ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM := hN.trans hNM
  have hM0 := zero_lt_one.trans_le hM
  let ε := min 1 (R / (8 * M ^ 3))
  have he : 0 < ε := by unfold ε; positivity
  have he' : ε ≤ 1 := min_le_left _ _
  have heR : 4 * M ^ 3 * ε < R := by
    have h := (le_div_iff₀ (show 0 < 8 * M ^ 3 by positivity)).mp
      (show ε ≤ R / (8 * M ^ 3) from min_le_right _ _)
    linarith
  refine ⟨ε, max 2 (2 * M ^ 3 / ε), he, le_trans (by norm_num) (le_max_left _ _),
    fun z hz hreg w r hr hr' hb hA => ?_⟩
  have hbr : ⁅z,w⁆ ≠ 0 := by
    intro hh
    rw [hh, map_zero, norm_zero] at hb
    have h := ((le_max_left _ _).trans_lt hA).trans_le
      (mul_le_mul_of_nonneg_right (show r ^ 2 ≤ r by rw [sq]; exact mul_le_of_le_one_right hr.le hr') (norm_nonneg _))
    linarith
  obtain ⟨u,hu,hub⟩ := hdual _ hbr
  obtain ⟨hus,hu',herr⟩ := step_bounds hM he he' hr hr' (norm_nonneg _) (norm_nonneg _)
    hb hA (hub.trans hNM)
  obtain ⟨g,hg,hd,hq⟩ := hstep u (hu'.trans_le (one_div_le_one_div_of_le
    (zero_lt_one.trans_le hD) hDM))
  have hzM := (hC z hz).trans hCM
  refine ⟨g,hg,(hd z).trans ?_,ψ.complex a,ha,fun v hv => ?_⟩
  · calc
      _ ≤ M * ‖E u‖ * M := by gcongr
      _ = ‖E u‖ * M ^ 2 := by ring
      _ ≤ _ := hus.le
  have hdiff : g • v - v - ⁅u,z⁆ = (g • z - z - ⁅u,z⁆) + (g • (v - z) - (v - z)) := by
    rw [show g • (v - z) = g • v - g • z from (conjugation G g).map_sub v z]
    abel
  have hnorm : ‖E (g • v - v - ⁅u,z⁆)‖ ≤ M * ‖E u‖ ^ 2 * M + M * ‖E u‖ * (ε * r) := by
    rw [hdiff, map_add]
    exact (norm_add_le _ _).trans (add_le_add ((hq z).trans (by gcongr))
      ((hd (v - z)).trans (by gcongr)))
  have hval : P.pairing.form ⁅u,z⁆ w = a := by
    rw [← lie_skew, map_neg, LinearMap.neg_apply, OrbitMeasuresProof.form_skew P.pairing hreg,
      neg_neg, hu]
  have hsmall : ‖P.pairing.form (g • v - v - ⁅u,z⁆) w‖ < R := by
    refine (hpair _ _).trans_lt (lt_of_le_of_lt ?_ (herr.trans_lt heR))
    gcongr
  have htriv := hψ _ (hRU (show P.pairing.form (g • v - v - ⁅u,z⁆) w ∈ Metric.ball 0 R by
    simpa using hsmall))
  rw [← sub_add_cancel (g • v - v) ⁅u,z⁆, map_add,
    LinearMap.add_apply, AddChar.map_add_eq_mul, hval, htriv, AddChar.map_zero_eq_one, one_mul]

end Group

end Langlands.Endoscopy.LieKernel.OrbitPhase
