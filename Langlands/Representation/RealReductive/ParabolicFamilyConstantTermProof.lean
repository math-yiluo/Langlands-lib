import Langlands.Representation.RealReductive.ParabolicDifferentialVanishingProof
import Langlands.Representation.RealReductive.ParabolicLineDifferentiation

/-! # Vanishing of nilradical integrals for a centrally finite family -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace Langlands.RealReductive.ParabolicPair

open RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "Ug" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra

private theorem hasDerivAt_split_normalization (Y H : P.splitZeroPart) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Real.exp (-P.rho (Y + s • H : P.splitZeroPart)) : ℂ))
      (-(P.rho H : ℂ) * (Real.exp (-P.rho (Y + t • H : P.splitZeroPart)) : ℂ)) t := by
  have h : HasDerivAt (fun s : ℝ => P.rho (Y + s • H : P.splitZeroPart)) (P.rho H) t := by
    simp only [AddMemClass.coe_add, SetLike.val_smul, map_add, map_smul, smul_eq_mul]
    exact hasDerivAt_const_add_iff _ |>.mpr (hasDerivAt_mul_const _)
  simpa only [Pi.neg_apply, Complex.ofReal_mul, Complex.ofReal_neg, mul_comm] using! h.neg.exp.ofReal_comp

set_option maxHeartbeats 1200000 in
/-- The normalized integrals on a split line satisfy the decaying parabolic system. -/
theorem parabolicFamilyConstantTerm : ParabolicFamilyConstantTermStatement P := by
  intro hXi hI d _ _ μN _ I hfin F hZ hc hb hd H hH b m Y
  let Z (t : ℝ) := Y + t • H
  let A (t : ℝ) : ℂ := Real.exp (-P.rho (Z t))
  let J (u : Ug) (W : P.splitZeroPart) := ∫ n, F u (P.nilradicalTranslate m W n) ∂μN
  have hi (u : Ug) (W : P.splitZeroPart) :=
    P.integrable_nilradicalTranslate_of_rapidXiDecay μN hXi (hc u) (hb u) m W
  let L : Ug →ₗ[ℂ] (ℝ → ℂ) := {
    toFun := fun u t => A t * J u (Z t)
    map_add' := by
      intro u v
      funext t
      simp only [J, map_add, Pi.add_apply, integral_add (hi u (Z t)) (hi v (Z t)), mul_add]
    map_smul' := by
      intro c u
      funext t
      simp only [J, map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul,
        integral_const_mul, mul_left_comm] }
  have hLZ (z : R.envelopingCenter) (hz : z ∈ I) (u : Ug) : L (z.val * u) = 0 := by
    funext t
    change A t * J _ (Z t) = 0
    simp [J, hZ z hz]
  let D (X : R.lieAlgebra) (u : Ug) := ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) * u
  have hdiff (X : R.lieAlgebra) (hX : X ∈ R.lieZeroGroup) (u : Ug) (W : P.splitZeroPart) (t : ℝ) :=
    P.hasDerivAt_integral_nilradicalTranslate μN hXi hI (hc u) (hc (D X u)) (hb u) (hb (D X u))
      X hX (hd X hX u) m W t
  have hLN (X : R.lieAlgebra) (hX : (X : 𝔸) ∈ P.nilradical) (u : Ug) : L (D X u) = 0 := by
    have hN (s : ℝ) : R.exp (s • X) ∈ P.nilradicalSubgroup :=
      P.exp_mem_nilradicalSubgroup (P.nilradical.smul_mem s hX)
    have hx : X ∈ R.lieZeroGroup := fun s => P.nilradicalSubgroup_le_zeroGroup (hN s)
    funext t
    have hconst (s : ℝ) (v : Ug) :
        (∫ n, F v (P.nilradicalTranslate m (Z t) n * ⟨R.exp (s • X), hx s⟩) ∂μN) = J v (Z t) :=
      P.integral_nilradicalTranslate_mul μN (F v) m (Z t) ⟨_, hN s⟩
    have hh := hdiff X hx u (Z t) 0
    simp only [hconst] at hh
    have h0 := hh.unique (hasDerivAt_const (0 : ℝ) (J u (Z t)))
    change A t * J (D X u) (Z t) = 0
    rw [h0, mul_zero]
  have hLD (u : Ug) (t : ℝ) : HasDerivAt (L u)
      (L (D (P.splitLieMap H) u) t - (P.rho H : ℂ) * L u t) t := by
    have h1 := hdiff (P.splitLieMap H) H.property u Y t
    simp only [← P.nilradicalTranslate_add_smul] at h1
    have h2 : HasDerivAt (fun s => J u (Z s)) (J (D (P.splitLieMap H) u) (Z t)) t := h1
    have h3 : HasDerivAt A (-(P.rho H : ℂ) * A t) t := P.hasDerivAt_split_normalization Y H t
    have h4 := h3.mul h2
    rw [neg_mul, neg_mul, mul_assoc, neg_add_eq_sub] at h4
    exact h4
  have hzero := P.parabolicDifferentialVanishing I hfin L hLZ hLN H (P.rho H) hLD
    (fun u => P.tendsto_normalized_nilradicalIntegral μN hXi (hb u) m Y H hH tendsto_abs_atTop_atTop)
    (fun u => P.tendsto_normalized_nilradicalIntegral μN hXi (hb u) m Y H hH tendsto_abs_atBot_atTop)
  refine ⟨hi b Y, ?_⟩
  have he : A 0 * J b (Z 0) = 0 := congrFun (LinearMap.congr_fun hzero b) 0
  have ha : A 0 ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  simpa only [Z, zero_smul, add_zero] using (mul_eq_zero.mp he).resolve_left ha

end Langlands.RealReductive.ParabolicPair
