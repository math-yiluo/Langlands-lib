import Langlands.Endoscopy.Weighted.FrobeniusCentralizer
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Exact twisted Frobenius equations on cosets -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.FrobeniusCentralizer
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- An equivariant embedding of the centralizer into a group with Frobenius
and a subgroup of Frobenius-fixed elements. -/
structure Cosets {J : Type u} [CommGroup J] (A : FrobeniusCentralizer J) (G : Type v) [Group G] where
  F : G →* G
  ι : J →* G
  inj : Function.Injective ι
  compat : ∀ t, F (ι t) = ι (A.frob t)
  K : Subgroup G
  fixed : ∀ {k}, k ∈ K → F k = k

namespace Cosets
variable {J : Type u} [CommGroup J] {A : FrobeniusCentralizer J} {G : Type v} [Group G]
  (P : A.Cosets G)

/-- The equation on representatives, with the centralizer parameter fixed. -/
def Fix (a : J) (x : G ⧸ P.K) : Prop := P.ι a * P.F x.out = x.out

theorem fix_mk (a : J) (g : G) : P.Fix a (QuotientGroup.mk g) ↔ P.ι a * P.F g = g := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (s := P.K) g
  rw [Fix, hk, map_mul, P.fixed k.property, ← mul_assoc, mul_left_inj]

variable {P}

theorem Fix.unique {a b : J} {x : G ⧸ P.K} (ha : P.Fix a x) (hb : P.Fix b x) : a = b :=
  P.inj (mul_right_cancel (ha.trans hb.symm))

variable (P)

theorem fix_translate (a t : J) (x : G ⧸ P.K) :
    P.Fix (A.boundary t * a) (P.ι t • x) ↔ P.Fix a x := by
  induction x using QuotientGroup.induction_on with
  | _ g =>
    change P.Fix _ (QuotientGroup.mk (P.ι t * g)) ↔ _
    have h : A.boundary t * a * A.frob t = t * a := by
      rw [mul_right_comm, show A.boundary t = t / A.frob t from rfl, div_mul_cancel]
    rw [P.fix_mk, P.fix_mk, map_mul P.F, P.compat, ← mul_assoc, ← map_mul, h,
      map_mul, mul_assoc, mul_right_inj]

/-- A principal multiple of the chosen twist satisfies the exact equation. -/
def Solves (j : J) (x : G ⧸ P.K) : Prop := ∃ r ∈ A.principal, P.Fix (r * j) x

/-- The obstruction class agrees with that of the twist, modulo principal
elements and Frobenius boundaries. -/
def Matches (j : J) (x : G ⧸ P.K) : Prop :=
  ∃ a, P.Fix a x ∧ a / j ∈ A.principal ⊔ A.boundary.range

theorem matches_iff (j : J) (x : G ⧸ P.K) :
    P.Matches j x ↔ ∃ t ∈ A.zeroDegree, P.Solves j (P.ι t • x) := by
  constructor
  · rintro ⟨a, ha, h⟩
    have hh : a / j ∈ A.principal ⊔ A.zeroDegree.map A.boundary := by
      obtain ⟨r, hr, _, ⟨s, rfl⟩, hs⟩ := Subgroup.mem_sup.mp h
      have hfull : s ∈ A.zeroDegree ⊔ A.boundary.ker := by rw [boundary, A.full]; trivial
      obtain ⟨d, hd, t, ht, rfl⟩ := Subgroup.mem_sup.mp hfull
      rw [map_mul, MonoidHom.mem_ker.mp ht, mul_one] at hs
      exact Subgroup.mem_sup.mpr ⟨r, hr, _, ⟨d, hd, rfl⟩, hs⟩
    obtain ⟨r, hr, _, ⟨d, hd, rfl⟩, he⟩ := Subgroup.mem_sup.mp hh
    refine ⟨d⁻¹, A.zeroDegree.inv_mem hd, r, hr, ?_⟩
    have he' : A.boundary d⁻¹ * a = r * j := by
      rw [map_inv, ← (eq_div_iff_mul_eq'.mp he), mul_comm r, mul_assoc, inv_mul_cancel_left]
    rw [← he']
    exact (P.fix_translate _ _ _).mpr ha
  · rintro ⟨t, _, r, hr, h⟩
    let a := (A.boundary t)⁻¹ * (r * j)
    refine ⟨a, (P.fix_translate _ t x).mp ?_, ?_⟩
    · rwa [show A.boundary t * a = r * j from mul_inv_cancel_left _ _]
    · apply Subgroup.mem_sup.mpr
      refine ⟨r, hr, _, ⟨t⁻¹, rfl⟩, ?_⟩
      rw [map_inv, eq_div_iff_mul_eq', mul_comm r, mul_assoc]

theorem solves_translate_iff {j : J} {x : G ⧸ P.K} (hx : P.Solves j x) (t : J) :
    P.Solves j (P.ι t • x) ↔ A.boundary t ∈ A.principal := by
  obtain ⟨r, hr, h⟩ := hx
  have ht := (P.fix_translate (r * j) t x).mpr h
  rw [← mul_assoc] at ht
  constructor
  · rintro ⟨s, hs, hs'⟩
    have he := mul_right_cancel (ht.unique hs')
    exact (A.principal.mul_mem_cancel_right hr).mp (he.symm ▸ hs)
  · exact fun h => ⟨_, A.principal.mul_mem h hr, ht⟩

theorem stabilizer_fixed {j : J} {x : G ⧸ P.K} (hx : P.Solves j x) {t : J}
    (ht : P.ι t • x = x) : A.frob t = t := by
  obtain ⟨r, _, h⟩ := hx
  have he := (P.fix_translate (r * j) t x).mpr h
  rw [ht] at he
  have hb : A.boundary t = 1 := mul_right_cancel ((he.unique h).trans (one_mul _).symm)
  exact (div_eq_one.mp hb).symm

/-- Lang surjectivity on the larger subgroup gives a unique exact coset over
each fixed coset for the specified centralizer parameter. -/
theorem existsUnique_exact {L : Subgroup G} (hK : P.K ≤ L)
    (hfixed : ∀ u ∈ L, P.F u = u → u ∈ P.K)
    (hlang : ∀ u ∈ L, ∃ k ∈ L, u * P.F k = k) (a : J) (g : G)
    (hg : (QuotientGroup.mk g : G ⧸ L) = QuotientGroup.mk (P.ι a * P.F g)) :
    ∃! x : G ⧸ P.K, P.Fix a x ∧ Subgroup.quotientMapOfLE hK x = QuotientGroup.mk g := by
  obtain ⟨k, hk, he⟩ := hlang _ (QuotientGroup.eq.mp hg)
  have he' : P.ι a * P.F (g * k) = g * k := by
    rw [map_mul, ← mul_assoc, ← inv_mul_eq_iff_eq_mul, ← mul_assoc]
    exact he
  refine ⟨QuotientGroup.mk (g * k), ⟨(P.fix_mk a _).mpr he', QuotientGroup.mk_mul_of_mem g hk⟩, ?_⟩
  intro x hx
  induction x using QuotientGroup.induction_on with
  | _ y =>
    have hy := (P.fix_mk a y).mp hx.1
    have hl : (QuotientGroup.mk y : G ⧸ L) = QuotientGroup.mk (g * k) :=
      hx.2.trans (QuotientGroup.mk_mul_of_mem g hk).symm
    apply QuotientGroup.eq.mpr
    apply hfixed _ (QuotientGroup.eq.mp hl)
    rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul]
    apply mul_left_cancel (a := P.ι a)
    rw [he', ← mul_assoc, hy, mul_inv_cancel_left]

end Cosets
end Langlands.Endoscopy.Weighted.FrobeniusCentralizer
