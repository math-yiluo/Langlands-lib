import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # The inverse-form pairing of complex-valued covectors -/

open Function LinearMap Module Set

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The vector representing a real component of a complex-valued covector. -/
def covectorRepresenter (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (c : ℂ →ₗ[ℝ] ℝ) (l : V →ₗ[ℝ] ℂ) : V :=
  (B.toDual hB).symm (c.comp l)

@[simp]
theorem bilinForm_covectorRepresenter (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (c : ℂ →ₗ[ℝ] ℝ) (l : V →ₗ[ℝ] ℂ) (v : V) :
    B (covectorRepresenter B hB c l) v = c (l v) :=
  LinearMap.BilinForm.apply_toDual_symm_apply _ _

/-- The inverse of a real symmetric form pairs complex-valued covectors bilinearly. -/
def inverseFormCovectorPairing (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (l m : V →ₗ[ℝ] ℂ) : ℂ :=
  m (covectorRepresenter B hB Complex.reLm l) +
    Complex.I * m (covectorRepresenter B hB Complex.imLm l)

theorem inverseFormCovectorPairing_eq_sum (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (hs : B.IsSymm) (l m : V →ₗ[ℝ] ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ V) :
    inverseFormCovectorPairing B hB l m = ∑ i, l (B.dualBasis hB b i) * m (b i) := by
  let d := B.dualBasis hB b
  let r := covectorRepresenter B hB Complex.reLm l
  let s := covectorRepresenter B hB Complex.imLm l
  have hdual (i : ι) (x : V) : B (d i) x = b.repr x i := by
    change B (B.dualBasis hB b i) x = _
    rw [LinearMap.BilinForm.dualBasis, Basis.map_apply, Basis.coe_dualBasis,
      ← LinearMap.BilinForm.toDual_def hB, LinearEquiv.apply_symm_apply, Basis.coord_apply]
  have hr (i : ι) : (l (d i)).re = b.repr r i := by
    change Complex.reLm (l (d i)) = _
    rw [← bilinForm_covectorRepresenter B hB Complex.reLm l (d i), hs.eq]
    exact hdual i r
  have hs' (i : ι) : (l (d i)).im = b.repr s i := by
    change Complex.imLm (l (d i)) = _
    rw [← bilinForm_covectorRepresenter B hB Complex.imLm l (d i), hs.eq]
    exact hdual i s
  have hsum (w : V) : (∑ i, (b.repr w i : ℂ) * m (b i)) = m w := by
    calc
      _ = ∑ i, m (b.repr w i • b i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, Algebra.smul_def]
        rfl
      _ = m w := by rw [← map_sum, b.sum_repr]
  change m r + Complex.I * m s = ∑ i, l (d i) * m (b i)
  rw [← hsum r, ← hsum s, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : ((l (d i)).re : ℂ) + Complex.I * ((l (d i)).im : ℂ) = l (d i) := by
    apply Complex.ext <;> simp
  rw [← hr, ← hs']
  calc
    _ = (((l (d i)).re : ℂ) + Complex.I * ((l (d i)).im : ℂ)) * m (b i) := by ring
    _ = _ := congrArg (· * m (b i)) h

theorem covectorRepresenter_comp_equiv (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (e : V ≃ₗ[ℝ] V) (he : ∀ x y, B (e x) (e y) = B x y)
    (c : ℂ →ₗ[ℝ] ℝ) (l : V →ₗ[ℝ] ℂ) :
    covectorRepresenter B hB c (l.comp e.toLinearMap) = e.symm (covectorRepresenter B hB c l) := by
  apply sub_eq_zero.mp
  apply hB.1
  intro w
  rw [map_sub, LinearMap.sub_apply, bilinForm_covectorRepresenter, ← he (e.symm _) w, e.apply_symm_apply,
    bilinForm_covectorRepresenter]
  exact sub_self _

theorem inverseFormCovectorPairing_comp_equiv (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (e : V ≃ₗ[ℝ] V) (he : ∀ x y, B (e x) (e y) = B x y) (l m : V →ₗ[ℝ] ℂ) :
    inverseFormCovectorPairing B hB (l.comp e.toLinearMap) (m.comp e.toLinearMap) =
      inverseFormCovectorPairing B hB l m := by
  simp only [inverseFormCovectorPairing, covectorRepresenter_comp_equiv B hB e he,
    LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply]

theorem covectorRepresenter_eq_subtype_of_annihilates (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    {P Q : Submodule ℝ V} (hpq : IsCompl P Q) (hOrth : ∀ (p : P) (q : Q), B (p : V) q = 0)
    (hBP : (B.restrict P).Nondegenerate)
    (c : ℂ →ₗ[ℝ] ℝ) (l : V →ₗ[ℝ] ℂ) (hl : ∀ q : Q, l q = 0) :
    covectorRepresenter B hB c l =
      ((covectorRepresenter (B.restrict P) hBP c (l.comp P.subtype) : P) : V) := by
  let v := covectorRepresenter (B.restrict P) hBP c (l.comp P.subtype)
  apply sub_eq_zero.mp
  apply hB.1
  intro w
  obtain ⟨p, hp, q, hq, rfl⟩ :=
    Submodule.mem_sup.mp (show w ∈ P ⊔ Q from hpq.sup_eq_top.symm ▸ Submodule.mem_top)
  have hv : B (v : V) p = c (l p) :=
    bilinForm_covectorRepresenter (B.restrict P) hBP c (l.comp P.subtype) ⟨p, hp⟩
  have hvq : B (v : V) q = 0 := hOrth v ⟨q, hq⟩
  have hql : l q = 0 := hl ⟨q, hq⟩
  change B (covectorRepresenter B hB c l - (v : V)) (p + q) = 0
  simp only [map_sub, LinearMap.sub_apply, bilinForm_covectorRepresenter, map_add, hv, hvq, hql,
    map_zero, add_zero, sub_self]

theorem apply_covectorRepresenter_eq_zero_of_skew (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (A : V →ₗ[ℝ] V) (hA : ∀ x y, B (A x) y = -B x (A y))
    (c : ℂ →ₗ[ℝ] ℝ) (l : V →ₗ[ℝ] ℂ) (hl : ∀ w, l (A w) = 0) :
    A (covectorRepresenter B hB c l) = 0 := by
  apply hB.1
  intro w
  rw [hA, bilinForm_covectorRepresenter, hl, map_zero, neg_zero]

end Langlands.Algebra
