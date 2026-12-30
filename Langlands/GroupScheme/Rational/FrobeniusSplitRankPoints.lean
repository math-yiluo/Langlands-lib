import Langlands.GroupScheme.Rational.FrobeniusSplitRank
import Langlands.GroupScheme.Absolute.NormalUnipotentBorelContainmentProof
import Langlands.GroupScheme.Reductive.RadicalFieldExtension.RationalSide
import Langlands.GroupScheme.Unipotent.PrimePowerPoints
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Geometric point groups in the Frobenius split rank comparison -/

noncomputable section

universe u r v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme.FrobeniusSplitRank

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Points

variable {K : Type u} [Field K] {I : Type r} {J : Type u}
  {Ω : Type r} [Field Ω] {X : Type v} [Group X]

/-- A unit in characteristic p killed by a power of p is trivial. -/
theorem unit_eq_one {p : ℕ} [Fact p.Prime] [CharP K p] {a : Kˣ} {m : ℕ}
    (h : a ^ (p ^ m) = 1) : a = 1 := by
  apply Units.ext
  apply iterateFrobenius_inj K p m
  change (a : K) ^ (p ^ m) = (1 : K) ^ (p ^ m)
  rw [one_pow]
  exact congrArg (fun u : Kˣ => (u : K)) h

/-- Elements of p-power order vanish under any homomorphism to a product of
multiplicative groups in characteristic p. -/
theorem kill (f : X →* (J → Kˣ)) {p : ℕ} [Fact p.Prime] [CharP K p]
    {x : X} (h : ∃ m : ℕ, x ^ (p ^ m) = 1) : f x = 1 := by
  obtain ⟨m, hm⟩ := h
  have he : f x ^ (p ^ m) = 1 := by rw [← map_pow, hm, map_one]
  funext j
  exact unit_eq_one (p := p) (m := m) (a := f x j) (congrFun he j)

/-- Roots can be taken coordinatewise, also in positive characteristic. -/
theorem exists_root [IsAlgClosed Ω] (x : I → Ωˣ) {n : ℕ} (hn : 0 < n) :
    ∃ y : I → Ωˣ, y ^ n = x := by
  have h (i : I) : ∃ a : Ωˣ, a ^ n = x i := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x i : Ω) hn
    have hz' : z ≠ 0 := by
      intro he
      rw [he, zero_pow hn.ne'] at hz
      exact (x i).ne_zero hz.symm
    refine ⟨Units.mk0 z hz', Units.ext ?_⟩
    exact hz
  choose y hy using h
  exact ⟨y, funext hy⟩

/-- Compare the torsion detected by two homomorphisms from the same group.
The coefficient fields may have different universes. -/
theorem card_le [IsAlgClosed K] [IsAlgClosed Ω] [Finite I] [Finite J]
    (p : ℕ) [Fact p.Prime] [CharP K p] [CharP Ω p]
    (π : X →* (I → Ωˣ)) (f : X →* (J → Kˣ)) (hπ : Function.Surjective π)
    (he : ∀ x, π x = 1 ↔ f x = 1) : Nat.card I ≤ Nat.card J := by
  let n := p + 1
  have hn : 1 < n := Nat.lt_succ_of_le (Fact.out : p.Prime).one_lt.le
  have : NeZero n := ⟨by omega⟩
  have : NeZero (n : K) := ⟨by
    rw [show n = p + 1 from rfl, Nat.cast_add, CharP.cast_eq_zero K p, Nat.cast_one, zero_add]
    exact one_ne_zero⟩
  have : NeZero (n : Ω) := ⟨by
    rw [show n = p + 1 from rfl, Nat.cast_add, CharP.cast_eq_zero Ω p, Nat.cast_one, zero_add]
    exact one_ne_zero⟩
  let a : (I → rootsOfUnity n Ω) → I → Ωˣ := fun x i => x i
  choose lift hlift using fun x => hπ (a x)
  have hb (x : I → rootsOfUnity n Ω) : f (lift x) ^ n = 1 := by
    rw [← map_pow, ← he, map_pow, hlift]
    funext i
    exact (mem_rootsOfUnity _ _).mp (x i).property
  let b : (I → rootsOfUnity n Ω) → J → rootsOfUnity n K := fun x j =>
    ⟨f (lift x) j, (mem_rootsOfUnity _ _).mpr (congrFun (hb x) j)⟩
  have hi : Function.Injective b := by
    intro x y hxy
    have h : f (lift x) = f (lift y) := funext fun j => congrArg Subtype.val (congrFun hxy j)
    have h' := (he (lift x / lift y)).mpr (by rw [map_div, h, div_self'])
    rw [map_div, hlift, hlift, div_eq_one] at h'
    exact funext fun i => Subtype.ext (congrFun h' i)
  have h := Nat.card_le_card_of_injective b hi
  rwa [Nat.card_fun, Nat.card_fun, HasEnoughRootsOfUnity.natCard_rootsOfUnity,
    HasEnoughRootsOfUnity.natCard_rootsOfUnity, Nat.pow_le_pow_iff_right hn] at h

end Points

section Solvability

variable {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]

omit [IsAlgClosed K] in
/-- The p-primary property passes to the Zariski closure, using a faithful
representation and the closed condition of unipotence in that representation. -/
theorem p_primary_closure (N : Subgroup (rationalPoints G))
    (hN : ∀ x ∈ N, ∃ m : ℕ, x ^ (p ^ m) = 1)
    (x : rationalPoints G) (hx : x ∈ pointClosureSubgroup G N) :
    ∃ m : ℕ, x ^ (p ^ m) = 1 := by
  obtain ⟨n, ρ, hρ⟩ := exists_mono_matrixRepresentation (G := G)
  have : Mono ρ.hom.hom := hρ
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst n
    exact ⟨0, ρ.rationalMatrix_injective (Subsingleton.elim _ _)⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hu (y : rationalPoints G) (hy : y ∈ N) :
      IsNilpotent ((ρ.rationalMatrix y : Matrix (Fin n) (Fin n) K) - 1) := by
    obtain ⟨m, hm⟩ := hN y hy
    have h := congrArg ρ.rationalMatrix hm
    rw [map_pow, map_one] at h
    refine ⟨p ^ m, ?_⟩
    rw [sub_pow_char_pow_of_commute p m (Commute.one_right _), one_pow, sub_eq_zero]
    exact congrArg (fun A : Matrix.GeneralLinearGroup (Fin n) K =>
      (A : Matrix (Fin n) (Fin n) K)) h
  obtain ⟨m, hm⟩ := RadicalFieldExtension.isNilpotent_of_mem_pointClosureSubgroup ρ N hu hx
  refine ⟨m, ρ.rationalMatrix_injective ?_⟩
  rw [map_pow, map_one]
  apply Units.ext
  have h0 : ((ρ.rationalMatrix x : Matrix (Fin n) (Fin n) K) - 1) ^ (p ^ m) = 0 :=
    pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le hm
  rw [sub_pow_char_pow_of_commute p m (Commute.one_right _), one_pow, sub_eq_zero] at h0
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  exact h0

/-- A group admitting a faithful realization by p-primary points is solvable. -/
theorem solvable_kernel {X : Type v} [Group X] (e : X →* rationalPoints G)
    (he : Function.Injective e) (hp : ∀ x : X, ∃ m : ℕ, x ^ (p ^ m) = 1) :
    Group.IsSolvable X := by
  obtain ⟨U, i, hi, hu, hcl⟩ := rationalPointClosureSubgroup K G e.range
  have : Smooth U.X.hom := hu
  have : IsAffineHom U.X.hom := hi.isAffineHom
  have : IsClosedImmersion i.hom.hom.left := hi
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  let a := rationalPoints.map i
  have ha : Function.Injective a := fun _ _ h => (cancel_mono i.hom.hom).mp h
  have hp' (x : rationalPoints G) (hx : x ∈ e.range) : ∃ m : ℕ, x ^ (p ^ m) = 1 := by
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨m, hm⟩ := hp y
    exact ⟨m, by rw [← map_pow, hm, map_one]⟩
  have hU : IsUnipotent U := by
    apply isUnipotent_of_forall_pow_prime_pow_eq_one (p := p)
    intro y
    obtain ⟨m, hm⟩ := p_primary_closure e.range hp' (a y) (by
      rw [mem_pointClosureSubgroup, ← hcl]
      exact ⟨_, rfl⟩)
    exact ⟨m, ha (by rw [map_pow, hm, map_one])⟩
  have : Group.IsSolvable (rationalPoints U) := isSolvable_points_of_isUnipotent hU _
  have : Group.IsSolvable a.range := Group.isSolvable_of_surjective a.rangeRestrict_surjective
  have hmem (x : X) : e x ∈ a.range := by
    apply mem_range_of_location_mem hi
    rw [hcl]
    exact subset_closure ⟨e x, ⟨x, rfl⟩, rfl⟩
  exact Group.isSolvable_of_isSolvable_injective (f := e.codRestrict a.range hmem)
    fun _ _ h => he (congrArg Subtype.val h)

/-- The closure of a geometric subgroup with p-primary kernel and abelian
quotient has solvable rational points. -/
theorem solvable_closure {A : Type r} [CommGroup A] (H : Subgroup (rationalPoints G))
    (π : H →* A) (hπ : ∀ x : H, π x = 1 → ∃ m : ℕ, x ^ (p ^ m) = 1) :
    Group.IsSolvable (pointClosureSubgroup G H) := by
  have : Group.IsSolvable π.ker := solvable_kernel (p := p) (H.subtype.comp π.ker.subtype)
    (H.subtype_injective.comp π.ker.subtype_injective) fun x => by
      obtain ⟨m, hm⟩ := hπ x.val x.property
      exact ⟨m, Subtype.ext hm⟩
  have : Group.IsSolvable H := Group.isSolvable_of_ker_le_range π.ker.subtype π
    (by rw [Subgroup.range_subtype])
  exact isSolvable_pointClosureSubgroup H

end Solvability

end Langlands.GroupScheme.FrobeniusSplitRank
