import Langlands.Endoscopy.GenericIntertwining.ScalarPower
import Langlands.Endoscopy.GenericIntertwining.IntegralDescent

/-! # Power tests for products of general linear groups -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
open ClassicalTits Matrix.GeneralLinearGroup Multiplicative

variable {B : Type*} [Group B] {H : Subgroup B}

/-- Some strictly positive power belongs to the test subgroup. -/
def InPower (H : Subgroup B) (g : B) : Prop := ∃ a : ℕ, a ≠ 0 ∧ g ^ a ∈ H

namespace InPower

theorem of_mem {g : B} (h : g ∈ H) : InPower H g := ⟨1, one_ne_zero, by rwa [pow_one]⟩

theorem mul {g h : B} (hg : InPower H g) (hh : InPower H h) (hc : Commute g h) :
    InPower H (g * h) := by
  obtain ⟨a, ha, ga⟩ := hg
  obtain ⟨b, hb, gb⟩ := hh
  refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
  rw [hc.mul_pow]
  exact H.mul_mem (by rw [pow_mul]; exact H.pow_mem ga b)
    (by rw [Nat.mul_comm, pow_mul]; exact H.pow_mem gb a)

theorem product {ι : Type*} (s : Finset ι) (g : ι → B)
    (hc : (s : Set ι).Pairwise fun i j => Commute (g i) (g j))
    (h : ∀ i ∈ s, InPower H (g i)) : InPower H (s.noncommProd g hc) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.noncommProd_empty] using of_mem H.one_mem
  | @insert i s hi ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
    refine (h i (Finset.mem_insert_self _ _)).mul
      (ih _ (fun j hj => h j (Finset.mem_insert_of_mem hj))) ?_
    refine Finset.noncommProd_induction _ _ _ (Commute (g i))
      (fun _ _ => Commute.mul_right) (Commute.one_right _) ?_
    exact fun j hj => hc (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj)
      (fun e => hi (e.symm ▸ hj))

theorem pi {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Group (A i)]
    (f : (∀ i, A i) →* B) (h : ∀ i (x : A i), InPower H (f (Pi.mulSingle i x)))
    (g : ∀ i, A i) : InPower H (f g) := by
  rw [← Finset.noncommProd_mulSingle g]
  erw [Finset.univ.map_noncommProd (fun i => Pi.mulSingle i (g i)) _ f]
  exact product _ _ _ (fun i _ => h i (g i))

/-- A nonzero positive valuation of the chosen scalar suffices, including
when the chosen element is a uniformizer in a smaller field. -/
theorem scalar_image {A : Type*} [Group A] (f : A →* B) (v : A →* Multiplicative ℤ)
    (π : A) (hp : 0 < (v π).toAdd) (hπ : f π ∈ H) (hu : ∀ u, v u = 1 → f u ∈ H)
    (x : A) : InPower H (f x) := by
  let a := (v π).toAdd.toNat
  let b := (v x).toAdd
  have ha : (a : ℤ) = (v π).toAdd := Int.toNat_of_nonneg hp.le
  have h : v (x ^ a / π ^ b) = 1 := by
    rw [map_div, div_eq_one, map_pow, map_zpow]
    apply toAdd.injective
    rw [toAdd_pow, toAdd_zpow, nsmul_eq_mul, zsmul_eq_mul, ha, mul_comm, Int.cast_id]
  refine ⟨a, by omega, ?_⟩
  have hh := hu _ h
  rw [map_div, map_pow, map_zpow] at hh
  simpa only [div_mul_cancel] using H.mul_mem hh (H.zpow_mem hπ b)

theorem gl {K : Type*} [Field K] {n : ℕ} (f : GeneralLinear n K →* B)
    (hi : ∀ g : B, g * g = 1 → g ∈ H)
    (hs : ∀ u : Kˣ, InPower H (f (scalar (Fin n) u))) (g : GeneralLinear n K) :
    InPower H (f g) := by
  by_cases hn : n = 0
  · subst n
    rw [show g = 1 from Subsingleton.elim _ _, map_one]
    exact of_mem H.one_mem
  obtain ⟨a, ha, ht⟩ := hs (det g)
  refine ⟨n * a, mul_ne_zero hn ha, ?_⟩
  rw [← map_pow]
  apply ScalarPower.pow_mem (H.comap f) _ g a
  · rwa [Subgroup.mem_comap, map_pow]
  · intro x hx
    exact hi (f x) (by rw [← map_mul, hx, map_one])

end InPower

namespace TorusGeneration

variable {G : Type*} [Group G] [TopologicalSpace G] {M : Subgroup G}
    {kind : Kind} {n : ℕ} {k : Type*} [Field k] {U : Frame kind n k G} {L : Levi kind n} {ϖ : kˣ}

/-- Compact subgroup elements and the integral split central torus tests. -/
def tests (U : Frame kind n k G) (L : Levi kind n) (M : Subgroup G) (ϖ : kˣ) : Subgroup M :=
  Subgroup.closure {t : M | (∃ V : Subgroup M, IsCompact (V : Set M) ∧ t ∈ V) ∨
    ∃ y ∈ L.splitCenter, U.read t.val = torus kind k y ϖ}

theorem compact {V : Subgroup M} (hv : IsCompact (V : Set M)) {m : M} (hm : m ∈ V) :
    m ∈ tests U L M ϖ := Subgroup.subset_closure (.inl ⟨V, hv, hm⟩)

theorem central {m : M} {y} (hy : y ∈ L.splitCenter) (he : U.read m.val = torus kind k y ϖ) :
    m ∈ tests U L M ϖ := Subgroup.subset_closure (.inr ⟨y, hy, he⟩)

theorem involution (m : M) (h : m * m = 1) : m ∈ tests U L M ϖ := by
  have hf : IsOfFinOrder m := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, zero_lt_two, (sq m).trans h⟩
  apply compact _ (Subgroup.mem_zpowers m)
  rw [← hf.powers_eq_zpowers]
  exact hf.finite_powers.isCompact

theorem gl {K : Type*} [Field K] {r : ℕ} (f : GeneralLinear r K →* M)
    (v : Kˣ →* Multiplicative ℤ) (π : Kˣ) (hp : 0 < (v π).toAdd)
    (hπ : f (scalar (Fin r) π) ∈ tests U L M ϖ)
    (hu : ∀ u, v u = 1 → f (scalar (Fin r) u) ∈ tests U L M ϖ)
    (g : GeneralLinear r K) : InPower (tests U L M ϖ) (f g) :=
  InPower.gl f involution (InPower.scalar_image (f.comp (scalar (Fin r))) v π hp hπ hu) g

/-- A presentation by general linear blocks needs only scalar continuity
and one integral central cocharacter per block. -/
theorem blocks {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ι → ℕ}
    {K : Type*} [Field K] [TopologicalSpace K]
    (f : (∀ i, GeneralLinear (r i) K) →* M)
    (v : Kˣ →* Multiplicative ℤ) (hv : IsCompact (v.ker : Set Kˣ))
    (π : Kˣ) (hp : 0 < (v π).toAdd)
    (hc : ∀ i, Continuous fun u => f (Pi.mulSingle i (scalar (Fin (r i)) u)))
    (he : ∀ i, ∃ y ∈ L.splitCenter,
      U.read (f (Pi.mulSingle i (scalar (Fin (r i)) π))).val = torus kind k y ϖ)
    (g : ∀ i, GeneralLinear (r i) K) : InPower (tests U L M ϖ) (f g) := by
  apply InPower.pi f _ g
  intro i x
  let j := f.comp (MonoidHom.mulSingle (fun i => GeneralLinear (r i) K) i)
  apply gl j v π hp _ _ x
  · obtain ⟨y, hy, h⟩ := he i
    exact central hy h
  · intro u hu
    let c := j.comp (scalar (Fin (r i)))
    exact compact (V := v.ker.map c) (hv.image (hc i)) ⟨u, hu, rfl⟩

theorem of_surjective {A : Type*} [Group A] (f : A →* M) (hs : Function.Surjective f)
    (h : ∀ g, InPower (tests U L M ϖ) (f g)) : TorusGeneration U L M ϖ := by
  intro m
  obtain ⟨g, rfl⟩ := hs m
  exact h g

end TorusGeneration
end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
