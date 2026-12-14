import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Algebra.Ring.Commute

/-! # Invertible members of commuting pencils -/
noncomputable section
set_option autoImplicit false
open Module

namespace Langlands.Global.WeilSiegel

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
local notation "E" => Module.End K V

private theorem independent_kernels (F : ι → E) (hc : ∀ i j, Commute (F i) (F j))
    (hd : ∀ i j, i ≠ j → ∀ v, F i v = 0 → F j v = 0 → v = 0)
    (s : Finset ι) (v : ι → V) (hv : ∀ i, F i (v i) = 0) (hs : ∑ i ∈ s, v i = 0) :
    ∀ i ∈ s, v i = 0 := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hs
    have he (j : ι) : F j (F i (v j)) = 0 := by
      change (F j * F i) (v j) = 0
      rw [(hc j i).eq, Module.End.mul_apply,hv,map_zero]
    have ht := congrArg (F i) hs
    rw [map_add, hv,zero_add,map_sum,map_zero] at ht
    have hz (j : ι) (hj : j ∈ s) : v j = 0 :=
      hd i j (by rintro rfl; contradiction) _ (ih _ he ht j hj) (hv j)
    rw [Finset.sum_eq_zero hz,add_zero] at hs
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hs
    · exact hz _ hj

variable [FiniteDimensional K V] [Infinite ι]

/-- An infinite family of commuting endomorphisms with pairwise disjoint
kernels contains a unit. -/
theorem exists_unit_of_commuting (F : ι → E) (hc : ∀ i j, Commute (F i) (F j))
    (hd : ∀ i j, i ≠ j → ∀ v, F i v = 0 → F j v = 0 → v = 0) :
    ∃ i, IsUnit (F i) := by
  by_contra! h
  have hn (i : ι) : ∃ v, F i v = 0 ∧ v ≠ 0 := by
    by_contra! hk
    have hi := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hk)
    exact h i ((Module.End.isUnit_iff _).mpr ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩)
  choose v hv hv' using hn
  apply Module.Finite.not_linearIndependent_of_infinite (R := K) v
  rw [linearIndependent_iff']
  intro s g hs i hi
  have hz := independent_kernels F hc hd s (fun j => g j • v j)
    (fun j => by rw [map_smul,hv,smul_zero]) hs i hi
  exact (smul_eq_zero.mp hz).resolve_right (hv' i)

/-- A commuting linear pencil with trivial common kernel is invertible
at some parameter from any infinite injectively parametrized subset. -/
theorem exists_unit_pencil (q : ι → K) (hq : Function.Injective q) (A B : E)
    (hc : Commute A B) (hd : ∀ v, A v = 0 → B v = 0 → v = 0) :
    ∃ i, IsUnit (A + q i • B) := by
  apply exists_unit_of_commuting
  · intro i j
    exact ((Commute.refl A).add_right (hc.smul_right _)).add_left
      ((hc.symm.add_right ((Commute.refl B).smul_right _)).smul_left _)
  intro i j hij v hi hj
  simp only [LinearMap.add_apply,LinearMap.smul_apply] at hi hj
  have he : (q i - q j) • B v = 0 := by
    rw [sub_smul,sub_eq_zero]
    exact add_left_cancel (hi.trans hj.symm)
  have hb := (smul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr (hq.ne hij))
  rw [hb,smul_zero,add_zero] at hi
  exact hd v hi hb

/-- The endomorphism expression for the varying coordinate of a shear,
with independent coefficients for the three nonconstant terms. -/
def linearShear {R A : Type*} [Ring A] [SMul R A] (X Y Z T : A) (r c s : R) : A :=
  Y + r • X + c • Z + s • (T * Z)

/-- A two-parameter shear can be made invertible when either of the first
two coefficients is a unit and a commuting unit acts on the last one. -/
theorem exists_unit_shear (q : ι → K) (hq : Function.Injective q) (hq₀ : ∃ i, q i = 0)
    (c : ι → K) (X Y Z T : E)
    (hT : IsUnit T) (hx : Commute T X) (hy : Commute T Y) (hz : Commute T Z)
    (h : IsUnit X ∨ IsUnit Y) :
    ∃ i j, IsUnit (linearShear X Y Z T (q i) (c i) (q j)) := by
  unfold linearShear
  have hm : ∃ i, IsUnit (Y + q i • X) := by
    rcases h with hu | hu
    · obtain ⟨u,hu⟩ := hu
      subst X
      obtain ⟨i,hi⟩ := exists_unit_pencil q hq (Y * (↑u⁻¹ : E)) 1 (Commute.one_right _)
        (fun _ _ h => h)
      refine ⟨i, ?_⟩
      simpa only [add_mul,mul_assoc,Units.inv_mul,mul_one,smul_mul_assoc,one_mul] using hi.mul u.isUnit
    · obtain ⟨i,hi⟩ := hq₀
      exact ⟨i, by simpa [hi] using hu⟩
  obtain ⟨i,u,hu⟩ := hm
  let W := Z * (↑u⁻¹ : E)
  have ht : Commute T (u : E) := hu.symm ▸ hy.add_right (hx.smul_right (q i))
  have hw : Commute T W := hz.mul_right ht.units_inv_right
  have hcomm : Commute (1 + c i • W) (T * W) :=
    (Commute.one_left _).add_left ((hw.symm.mul_right (Commute.refl W)).smul_left _)
  have hd (v : V) (h1 : (1 + c i • W : E) v = 0) (h2 : (T * W) v = 0) : v = 0 := by
    have hv : W v = 0 := ((Module.End.isUnit_iff T).mp hT).injective (h2.trans (map_zero T).symm)
    simpa [hv] using h1
  obtain ⟨j,hj⟩ := exists_unit_pencil q hq _ _ hcomm hd
  refine ⟨i,j,?_⟩
  rw [← hu]
  simpa only [W,add_mul,mul_assoc,Units.inv_mul,mul_one,smul_mul_assoc,one_mul] using hj.mul u.isUnit

end Langlands.Global.WeilSiegel
