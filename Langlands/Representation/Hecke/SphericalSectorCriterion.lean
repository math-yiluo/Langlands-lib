import Langlands.Representation.Hecke.SphericalCrossings
import Langlands.Representation.Hecke.SphericalCriterion

/-! # From normalized alcove operators to the spherical character bound obstruction -/

noncomputable section

namespace Langlands.Hecke.SphericalTranslation.Sector

open Geometry.Building Geometry.Building.AffineRootSystem
open MeasureTheory MeasureTheory.Measure HeckeAlgebra
open scoped Classical

variable {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V A]
  {Ψ : Set (A →ᵃ[ℝ] ℝ)} {x : A} (C : Sector Ψ x)
  {R : Type*} [Ring R] [Algebra ℂ R] {N : affineWeylGroup Ψ → R} {c : ℂ}
  (H : Rules C.gal N c)

private theorem prod_dom (L : List C.base.support) : C.Dominant (L.map C.delta).sum := by
  intro a ha
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.sum_cons, map_add]
    exact add_nonneg (C.delta_dom i a ha) ih

private theorem sum_delta (L : List C.base.support) :
    (L.map C.delta).sum + (L.map fun j => C.cor j.val).sum = L.length • C.ray := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.length_cons,
      succ_nsmul, ← ih, delta]
    abel

include H in
theorem pow_t (n : ℕ) : N C.t ^ n = N (C.t ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, H.one]
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    apply H.mul_of_add (C.len_add (C.t_shift.pow n) C.t_shift _ C.ray_dom)
    intro a ha
    rw [map_nsmul]
    exact nsmul_nonneg (C.ray_dom _ ha) _

include H in
private theorem prod_b (L : List C.base.support) :
    (L.map fun i => N (C.b i)).prod = N (L.map C.b).prod := by
  induction L with
  | nil => exact H.one.symm
  | cons i L ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih]
    exact H.mul_of_add (C.len_add (C.b_shift i) (IsShift.prod C.b_shift L)
      (C.delta_dom i) (C.prod_dom L))

include H in
theorem product : (C.list.map fun i => N (C.b i)).prod * N C.t = N C.t ^ C.list.length := by
  rw [C.prod_b H, C.pow_t H, H.mul_of_add (C.len_add (IsShift.prod C.b_shift C.list)
    C.t_shift (C.prod_dom C.list) C.ray_dom)]
  exact congrArg N (((IsShift.prod C.b_shift C.list).mul C.t_shift).eq
    (C.t_shift.pow _) (C.sum_delta C.list))

include H in
theorem commute {g h : affineWeylGroup Ψ} {u v : V} (hg : IsShift g u) (hh : IsShift h v)
    (hu : C.Dominant u) (hv : C.Dominant v) : Commute (N g) (N h) := by
  change N g * N h = N h * N g
  rw [H.mul_of_add (C.len_add hg hh hu hv), H.mul_of_add (C.len_add hh hg hv hu),
    (hg.commute hh).eq]

include H in
theorem wall (i : C.base.support) :
    let S := N (C.s i) - c • (1 : R)
    N C.t * S * N C.t = N (C.b i) ^ 2 * S + c • (N (C.b i) ^ 2 + N (C.b i) * N C.t) :=
  H.wall (C.simple i) (C.w_s i) (C.len_t i) (C.w_sq i) (C.r_w_sq i)
    (C.len_add (C.b_shift i) (C.b_shift i) (C.delta_dom i) (C.delta_dom i))
    (C.len_shift (C.b_shift i) (C.delta_dom i) (C.w_ge i)) (C.overlap i)

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {K I : OpenSubgroup G} {hK : IsCompact (K : Set G)} {hI : IsCompact (I : Set G)}

/-- Normalized alcove operators satisfying the gallery relations and the character
of the compact subgroup at the special point give the translation obstruction. -/
def data (hIK : I ≤ K) (N : affineWeylGroup Ψ → Corner μ I hI)
    (c : ℝ) (hc : 0 ≤ c) (H : Rules C.gal N (c : ℂ))
    (orth : ∀ g h, (star (N g) * N h) 1 = if g = h then (1 : Corner μ I hI) 1 else 0)
    (fixing : ∀ s, C.gal.Simple s → s.val x = x → ∃ d : ℝ, 0 < d ∧
      (N s - (c : ℂ) • (1 : Corner μ I hI)) * Corner.inclusion μ K hK hI hIK 1 =
        (d : ℂ) • Corner.inclusion μ K hK hI hIK 1) : TranslationData μ K hK where
  I := I
  hI := hI
  hIK := hIK
  ι := C.base.support
  T := N C.t
  B i := N (C.b i)
  unit := H.unit _
  orthogonal i j := by rw [C.pow_t H, C.pow_t H, orth]; simp only [C.t_pow_injective.eq_iff]
  commute i := C.commute H C.t_shift (C.b_shift i) C.ray_dom (C.delta_dom i)
  pairwise i j := C.commute H (C.b_shift i) (C.b_shift j) (C.delta_dom i) (C.delta_dom j)
  wall i := by
    obtain ⟨d, hd, he⟩ := fixing _ (C.simple i) (C.s_fix i)
    exact ⟨_, c, d, hc, hd, he, C.wall H i⟩
  L := C.list
  product := C.product H

end Langlands.Hecke.SphericalTranslation.Sector
