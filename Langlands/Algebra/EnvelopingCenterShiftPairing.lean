import Langlands.Algebra.EnvelopingCenterShiftSeparation
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Vanishing of a continuous pairing by finite centre shift separation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra

variable {K A B D T : Type*} [Field K] [IsAlgClosed K]
  [CommRing A] [CommRing B] [CommRing D]
  [Algebra K A] [Algebra K B] [Algebra K D] [Module.Finite K D]

/-- Outside the finite exceptional set, the cofinite ideal and the kernel of the
shifted coefficient map together generate the unit ideal in the source algebra. -/
theorem finiteCenterShiftSeparation_comaximal
    (p : A →ₐ[K] B) (hp : p.Finite) (J : Ideal A) (hJ : Module.Finite K (A ⧸ J))
    (y : B) (d : D) (shift : T → K) (theta : T → B →ₐ[K] D)
    (htheta : ∀ t, theta t y = d + algebraMap K D (shift t)) :
    ∃ bad : Finset K, ∀ t, shift t ∉ bad →
      J ⊔ RingHom.ker ((theta t).comp p).toRingHom = ⊤ := by
  obtain ⟨bad, hbad⟩ := finiteCenterShiftSeparation p hp J hJ y d shift theta htheta
  refine ⟨bad, fun t ht => ?_⟩
  let f := ((theta t).comp p).toRingHom
  have hcomp : f.comp (algebraMap K A) = algebraMap K D :=
    RingHom.ext ((theta t).comp p).commutes
  have hInt : f.IsIntegral := by
    apply RingHom.IsIntegral.tower_top (algebraMap K A) f
    rw [hcomp]
    exact IsIntegral.of_finite K
  apply (Ideal.map_eq_top_iff_of_ker_le f le_sup_right hInt).mp
  rw [Ideal.map_sup, RingHom.map_ker, sup_bot_eq]
  exact hbad t ht

private theorem dense_notMem_finite_of_nonzero_linearMap {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (shift : E →L[ℝ] ℂ) (hshift : shift ≠ 0) (bad : Finset ℂ) :
    Dense {t | shift t ∉ bad} := by
  obtain ⟨v, hv⟩ : ∃ v, shift v ≠ 0 := by
    by_contra! h
    exact hshift (ContinuousLinearMap.ext fun x => h x)
  intro x
  let line (r : ℝ) := x + r • v
  have hline : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
  have hinj : Function.Injective (shift ∘ line) := by
    intro r s h
    change shift (x + r • v) = shift (x + s • v) at h
    simp only [map_add, map_smul, Complex.real_smul] at h
    exact Complex.ofReal_injective (mul_right_cancel₀ hv (add_left_cancel h))
  let blocked := (shift ∘ line) ⁻¹' (bad : Set ℂ)
  have hf : blocked.Finite := bad.finite_toSet.preimage hinj.injOn
  have hd := (dense_univ : Dense (Set.univ : Set ℝ)).sdiff_finite hf
  have h := map_mem_closure hline (hd (0 : ℝ))
    (show Set.MapsTo line (Set.univ \ blocked) {t | shift t ∉ bad} from fun _ hr => hr.2)
  simpa only [line, zero_smul, add_zero] using h

/-- At a dense set of parameters the shifted image of a fixed cofinite ideal contains
the identity in the finite coefficient algebra. -/
theorem dense_exists_mem_ideal_shift_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ D] [Module.Finite ℂ D]
    (p : A →ₐ[ℂ] B) (hp : p.Finite) (J : Ideal A) (hJ : Module.Finite ℂ (A ⧸ J))
    (y : B) (d : D) (shift : E →L[ℝ] ℂ) (hshift : shift ≠ 0) (theta : E → B →ₐ[ℂ] D)
    (htheta : ∀ t, theta t y = d + algebraMap ℂ D (shift t)) :
    Dense {t | ∃ z ∈ J, theta t (p z) = 1} := by
  obtain ⟨bad, hbad⟩ := finiteCenterShiftSeparation_comaximal p hp J hJ y d shift theta htheta
  apply (dense_notMem_finite_of_nonzero_linearMap shift hshift bad).mono
  intro t ht
  obtain ⟨z, hz, w, hw, heq⟩ := Submodule.mem_sup.mp
    ((Ideal.eq_top_iff_one _).mp (hbad t ht))
  refine ⟨z, hz, ?_⟩
  have hw' : theta t (p w) = 0 := hw
  have h := congrArg ((theta t).comp p) heq
  simpa only [map_add, map_one, AlgHom.comp_apply, hw', add_zero] using h

omit [IsAlgClosed K] in
/-- A linear functional on the source algebra which vanishes on both comaximal ideals
vanishes at the identity. -/
private theorem apply_one_eq_zero_of_sup_eq_top (J I : Ideal A) (h : J ⊔ I = ⊤)
    (b : A →ₗ[K] K) (hbJ : ∀ z ∈ J, b z = 0) (hbI : ∀ z ∈ I, b z = 0) : b 1 = 0 := by
  obtain ⟨z, hz, w, hw, e⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
  rw [← e, map_add, hbJ z hz, hbI w hw, add_zero]

/-- The value at the identity of a family of pairings vanishes if it is continuous in
an imaginary parameter and the pairing kills a fixed cofinite ideal and the kernel
of a shifted finite centre comparison with one nonzero real-linear shift. -/
def FiniteCenterShiftPairingStatement : Prop :=
  ∀ {A B D E : Type*} [CommRing A] [CommRing B] [CommRing D]
    [Algebra ℂ A] [Algebra ℂ B] [Algebra ℂ D] [Module.Finite ℂ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (p : A →ₐ[ℂ] B), p.Finite → ∀ (J : Ideal A), Module.Finite ℂ (A ⧸ J) →
    ∀ (y : B) (d : D) (shift : E →L[ℝ] ℂ), shift ≠ 0 → ∀ (theta : E → B →ₐ[ℂ] D),
    (∀ t, theta t y = d + algebraMap ℂ D (shift t)) →
    ∀ pair : E → (A →ₗ[ℂ] ℂ), Continuous (fun t => pair t 1) →
    (∀ t z, z ∈ J → pair t z = 0) →
    (∀ t z, z ∈ RingHom.ker ((theta t).comp p).toRingHom → pair t z = 0) →
    ∀ t, pair t 1 = 0

theorem finiteCenterShiftPairing : FiniteCenterShiftPairingStatement := by
  intro A B D E _ _ _ _ _ _ _ _ _ p hp J hJ y d shift hshift theta htheta pair hpair hJpair hKerpair
  obtain ⟨bad, hbad⟩ := finiteCenterShiftSeparation_comaximal p hp J hJ y d shift theta htheta
  have hd := dense_notMem_finite_of_nonzero_linearMap shift hshift bad
  have hclosed : IsClosed {t | pair t 1 = 0} := isClosed_eq hpair continuous_const
  have hs : {t | shift t ∉ bad} ⊆ {t | pair t 1 = 0} := by
    intro t ht
    exact apply_one_eq_zero_of_sup_eq_top J _ (hbad t ht) (pair t) (hJpair t) (hKerpair t)
  intro t
  exact (hclosed.closure_subset_iff.mpr hs) (hd t)

end Langlands.Algebra
