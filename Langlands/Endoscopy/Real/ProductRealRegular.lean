import Langlands.Endoscopy.Real.ProductRealCartan
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Density of regular compact Cartan coordinates -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

variable {s : Shape}

abbrev Torus (s : Shape) := Index s → Circle
abbrev Signed (s : Shape) := Index s × Bool

def coords (t : Torus s) : Coordinates s := fun j => Circle.toUnits (t j)

def coordinate (a : Signed s) : Torus s →* Circle where
  toFun t := if a.2 then (t a.1)⁻¹ else t a.1
  map_one' := by simp
  map_mul' x y := by simp only [Pi.mul_apply]; split <;> simp [mul_comm]

theorem coordinate_continuous (a : Signed s) : Continuous (coordinate a) := by
  change Continuous (fun t : Torus s => if a.2 then (t a.1)⁻¹ else t a.1)
  split_ifs <;> fun_prop

theorem zpow_separate {n m : ℤ} (h : ∀ z : Circle, z ^ n = z ^ m) : n = m := by
  by_contra hne
  let : NeZero (n - m) := ⟨sub_ne_zero.mpr hne⟩
  obtain ⟨z,hz⟩ := (Circle.isQuotientCoveringMap_zpow (n - m)).surjective (-1)
  change z ^ (n - m) = -1 at hz
  rw [zpow_sub, h, mul_inv_cancel] at hz
  have hbad := congrArg (fun u : Circle => (u : ℂ)) hz
  norm_num at hbad

theorem coordinate_injective : Function.Injective (coordinate (s := s)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have hj : i = j := by
    by_contra hij
    have he := DFunLike.congr_fun h (fun r => if r = i then (-1 : Circle) else 1)
    have hh := congrArg (fun u : Circle => (u : ℂ)) he
    cases b <;> cases c <;> norm_num [coordinate, Ne.symm hij] at hh
  subst j
  have he : (if b then (-1 : ℤ) else 1) = (if c then -1 else 1) := by
    apply zpow_separate
    intro z
    have := DFunLike.congr_fun h (fun _ => z)
    cases b <;> cases c <;> simp [coordinate] at this ⊢ <;> assumption
  cases b <;> cases c <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> norm_num at *

theorem dense_neq {f g : Torus s →* Circle} (hne : f ≠ g) : Dense {t | f t ≠ g t} := by
  let H := f.eqLocus g
  change Dense (H : Set (Torus s))ᶜ
  rw [← interior_compl_eq_empty_iff_dense, compl_compl]
  by_contra h
  obtain ⟨t, ht⟩ := Set.nonempty_iff_ne_empty.mpr h
  have ho := H.isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.mp ht)
  have hc : IsClopen (H : Set (Torus s)) := ⟨H.isClosed_of_isOpen ho, ho⟩
  have hu := hc.eq_univ ⟨1, H.one_mem⟩
  apply hne
  apply MonoidHom.ext
  intro u
  change u ∈ (H : Set (Torus s))
  rw [hu]
  exact Set.mem_univ _

theorem dense_signed : Dense {t : Torus s | Function.Injective fun a : Signed s => coordinate a t} := by
  let P := {p : Signed s × Signed s // p.1 ≠ p.2}
  let U (p : P) := {t | coordinate p.val.1 t ≠ coordinate p.val.2 t}
  have h : Dense (⋂ p, U p) := dense_iInter_of_isOpen
    (fun _ => isOpen_ne_fun (coordinate_continuous _) (coordinate_continuous _))
    (fun p => dense_neq (coordinate_injective.ne p.property))
  refine h.mono fun t ht a b he => ?_
  by_contra hn
  exact Set.mem_iInter.mp ht (⟨(a,b), hn⟩ : P) he

theorem regular_of_injective {t : Torus s}
    (ht : Function.Injective fun a : Signed s => coordinate a t) : Regular (coords t) := by
  let F (a : Signed s) := Circle.toUnits (coordinate a t)
  have hf : Function.Injective F := by
    intro i j h
    exact ht (Circle.ext (congrArg Units.val h))
  have hi (i : Index s) (b : Bool) : (F (i,b))⁻¹ = F (i,!b) := by
    cases b <;> apply Units.ext <;> simp [F, coordinate, Units.val_inv_eq_inv_val]
  have hn (i : Index s) (b : Bool) : F (i,b) ^ 2 ≠ 1 := by
    rw [Ne, sq, mul_eq_one_iff_inv_eq, hi]
    exact hf.ne (by simp)
  constructor
  · intro j
    exact ⟨Circle.norm_coe (t j), hn j false⟩
  · intro w
    have hw (j : Index s) : act w (coords t) j = F (w.1 j, w.2 j) := by
      simp only [act, coords, F, coordinate, MonoidHom.coe_mk, OneHom.coe_mk]
      split <;> simp [map_inv]
    unfold roots
    simp only [hw]
    refine Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (pow_ne_zero _ ?_) ?_
    · apply sub_ne_zero.mpr
      rw [Ne, ← Units.val_pow_eq_pow_val, ← Units.val_one (α := ℂ), Units.val_inj, hi]
      exact (hn _ _).symm
    · refine Finset.prod_ne_zero_iff.mpr fun i hij => mul_ne_zero ?_ ?_
      · apply sub_ne_zero.mpr
        rw [Ne, ← Units.val_one (α := ℂ), Units.val_inj, eq_comm, inv_mul_eq_one]
        exact hf.ne (fun h => (Finset.mem_Iio.mp hij).ne' (w.1.injective (congrArg Prod.fst h)))
      · apply sub_ne_zero.mpr
        rw [Ne, ← Units.val_one (α := ℂ), Units.val_inj, eq_comm, inv_eq_one, mul_eq_one_iff_inv_eq, hi]
        exact hf.ne (fun h => (Finset.mem_Iio.mp hij).ne' (w.1.injective (congrArg Prod.fst h)))

theorem dense_regular (s : Shape) : Dense {t : Torus s | Regular (coords t)} :=
  dense_signed.mono fun _ => regular_of_injective

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
