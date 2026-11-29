import Langlands.Algebra.EnvelopingCenterQuotients
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-! # Separation by a finite centre restriction and a scalar shift -/

noncomputable section

set_option autoImplicit false

open Polynomial

namespace Langlands.Algebra

variable {K A B D T : Type*} [Field K] [IsAlgClosed K]
  [CommRing A] [CommRing B] [CommRing D]
  [Algebra K A] [Algebra K B] [Algebra K D]

private theorem exists_finset_isUnit_aeval_add_algebraMap [Module.Finite K D]
    (q : Polynomial K) (hq : q.Monic) (d : D) :
    ∃ bad : Finset K, ∀ z ∉ bad, IsUnit (q.aeval (d + algebraMap K D z)) := by
  classical
  obtain ⟨r, hr, hr0⟩ := IsIntegral.of_finite K d
  refine ⟨(q.roots.toFinset.product r.roots.toFinset).image (fun ab => ab.1 - ab.2), ?_⟩
  intro z hz
  by_contra h
  rw [(IsAlgClosed.splits q).eq_prod_roots_of_monic hq] at h
  obtain ⟨a, ha, ha0⟩ := spectrum.exists_mem_of_not_isUnit_aeval_prod h
  have hb : a - z ∈ spectrum K d := by
    simpa only [spectrum.mem_iff, map_sub, sub_sub, add_comm (algebraMap K D z) d] using ha
  have hb0 := spectrum.subset_polynomial_aeval d r ⟨a - z, hb, rfl⟩
  have hrEval : r.aeval d = 0 := hr0
  have hbEval : r.eval (a - z) = 0 := by
    rw [hrEval, spectrum.mem_iff, sub_zero] at hb0
    by_contra hne
    exact hb0 ((isUnit_iff_ne_zero.mpr hne).map (algebraMap K D))
  exact hz (Finset.mem_image.mpr ⟨(a, a - z), Finset.mem_product.mpr
    ⟨Multiset.mem_toFinset.mpr ((mem_roots hq.ne_zero).mpr ha0),
      Multiset.mem_toFinset.mpr ((mem_roots hr.ne_zero).mpr hbEval)⟩,
    sub_sub_cancel _ _⟩)

/-- A cofinite ideal extended along a finite algebra map becomes the unit ideal in a
finite-dimensional coefficient algebra outside finitely many shifts of a single element. -/
def FiniteCenterShiftSeparationStatement : Prop :=
  ∀ {K A B D T : Type*} [Field K] [IsAlgClosed K]
    [CommRing A] [CommRing B] [CommRing D]
    [Algebra K A] [Algebra K B] [Algebra K D] [Module.Finite K D],
    ∀ (p : A →ₐ[K] B), p.Finite → ∀ (J : Ideal A),
    Module.Finite K (A ⧸ J) →
    ∀ (y : B) (d : D) (shift : T → K) (theta : T → B →ₐ[K] D),
      (∀ t, theta t y = d + algebraMap K D (shift t)) →
      ∃ bad : Finset K, ∀ t, shift t ∉ bad →
        J.map ((theta t).comp p).toRingHom = ⊤

theorem finiteCenterShiftSeparation : FiniteCenterShiftSeparationStatement := by
  intro K A B D T _ _ _ _ _ _ _ _ _ p hp J hJ y d shift theta htheta
  let I := J.map p.toRingHom
  let : Module.Finite K (A ⧸ J) := hJ
  let : Module.Finite K (B ⧸ I) := quotientFinite_map p hp J
  obtain ⟨q, hq, hq0⟩ := IsIntegral.of_finite K (Ideal.Quotient.mk I y)
  have hy : q.aeval y ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact ((aeval_algHom_apply (Ideal.Quotient.mkₐ K I) y q).symm.trans hq0)
  obtain ⟨bad, hbad⟩ := exists_finset_isUnit_aeval_add_algebraMap q hq d
  refine ⟨bad, fun t ht => ?_⟩
  have hu : IsUnit (theta t (q.aeval y)) := by
    rw [← aeval_algHom_apply, htheta t]
    exact hbad (shift t) ht
  have hm : theta t (q.aeval y) ∈ I.map (theta t).toRingHom :=
    Ideal.mem_map_of_mem _ hy
  rw [Ideal.map_map] at hm
  exact Ideal.eq_top_of_isUnit_mem _ hm hu

end Langlands.Algebra
