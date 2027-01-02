import Langlands.Endoscopy.Weighted.RestrictedOrbitIndex

/-! # Finite coordinates for restricted matching tuples -/

noncomputable section
universe u t w r
namespace Langlands.Endoscopy.Weighted.LangSubgroup.IndexedOrbits
open Filter
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

section Single
variable {G J : Type u} [Group G] [CommGroup J] {S : LangSubgroup G} {I : Type t}
    {Y : Type w} [AddCommGroup Y] (O : S.IndexedOrbits J I Y)

/-- The cell containing the identity has ordinary index zero. -/
theorem identity_cell (h : O.orbits.test (QuotientGroup.mk (1 : G))) :
    ∃ c : I, O.value c = 0 ∧ (O.orbits.embed (O.orbits.adjust c) • O.orbits.rep c).out ∈
      S.integral := by
  obtain ⟨c, t, ht⟩ := O.orbits.covers _ h 1 (by rw [S.defect_mk, map_one, map_one, div_one])
  refine ⟨c, ?_, O.orbits.adjust_integral c t (by rw [ht, S.integral_out_mk]; exact S.integral.one_mem)⟩
  let L := O.orbits.translate O.action.toMonoidHom O.compat (fun _ => t)
  have he : L.rep c = QuotientGroup.mk (1 : G) := ht
  have hz : L.twist c = 1 := by
    apply L.inj
    rw [L.equation, he, S.defect_mk, map_one, map_one, div_one]
  have hv := O.translated_value (fun _ => t) c
  change O.localIndex (Additive.ofMul (QuotientGroup.mk (L.twist c))) = -O.value c at hv
  rw [hz, QuotientGroup.mk_one, ofMul_one, map_zero] at hv
  exact neg_eq_zero.mp hv.symm

end Single

variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
  {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
  {Y : V → Type w} [∀ i, AddCommGroup (Y i)]
  (O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i))

/-- Outside these places there is at most one cell and the identity passes
its integral test. The two conditions give existence as well as uniqueness. -/
structure ExceptionalSet where
  places : Finset V
  single : ∀ i ∉ places, Subsingleton (I i)
  integral : ∀ i ∉ places, (O i).orbits.test (QuotientGroup.mk (1 : G i))

namespace ExceptionalSet

def ofCofinite (hs : ∀ᶠ i in cofinite, Subsingleton (I i))
    (hi : ∀ᶠ i in cofinite, (O i).orbits.test (QuotientGroup.mk (1 : G i))) : ExceptionalSet O where
  places := (eventually_cofinite.mp (hs.and hi)).toFinset
  single _ h := (not_not.mp (mt (eventually_cofinite.mp (hs.and hi)).mem_toFinset.mpr h)).1
  integral _ h := (not_not.mp (mt (eventually_cofinite.mp (hs.and hi)).mem_toFinset.mpr h)).2

variable {O} (Z : ExceptionalSet O)

def enlarge (W : Finset V) (h : Z.places ⊆ W) : ExceptionalSet O where
  places := W
  single i hi := Z.single i (mt (@h i) hi)
  integral i hi := Z.integral i (mt (@h i) hi)

theorem outside (i : V) (hi : i ∉ Z.places) (c : I i) :
    (O i).value c = 0 ∧ (((family O).place i).rep c).out ∈ (S i).integral := by
  obtain ⟨d, hd⟩ := (O i).identity_cell (Z.integral i hi)
  rw [(Z.single i hi).elim c d]
  exact hd

/-- The restricted condition now follows from the tests outside a fixed finite set. -/
def member (c : ∀ i, I i) : (family O).Members := ⟨c, by
  filter_upwards [Z.places.finite_toSet.compl_mem_cofinite] with i hi
  exact (Z.outside i hi (c i)).2⟩

/-- Restriction to the exceptional places, with inverse extending by the unique
cell at every other place. -/
def restrict : (family O).Members ≃ (∀ i : Z.places, I i.val) where
  toFun c i := c.val i.val
  invFun f := Z.member fun i => if h : i ∈ Z.places then f ⟨i,h⟩ else
    ((O i).identity_cell (Z.integral i h)).choose
  left_inv c := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ Z.places
    · simp only [member, dite_eq_left h]
    · exact (Z.single i h).elim _ _
  right_inv f := by
    funext i
    simp only [member, dite_eq_left i.property]

variable {B : Type r} [AddCommGroup B] (f : ∀ i, Y i →+ B)

theorem sum (c : (family O).Members) :
    (∑ᶠ i, f i ((O i).value (c.val i))) = ∑ i : Z.places, f i.val ((O i.val).value (Z.restrict c i)) := by
  rw [finsum_eq_sum_of_support_subset (s := Z.places)]
  · exact (Finset.sum_coe_sort Z.places (fun i => f i ((O i).value (c.val i)))).symm
  · intro i hi
    by_contra h
    exact hi ((congrArg (f i) (Z.outside i h (c.val i)).1).trans (map_zero _))

/-- Preserve any prescribed sum of ordinary indices under restriction. -/
def fibre (b : B) :
    {c : (family O).Members // (∑ᶠ i, f i ((O i).value (c.val i))) = b} ≃
    {c : ∀ i : Z.places, I i.val // (∑ i : Z.places, f i.val ((O i.val).value (c i))) = b} :=
  Equiv.subtypeEquiv Z.restrict fun c => by rw [Z.sum f c]

theorem fibre_apply (b : B)
    (c : {c : (family O).Members // (∑ᶠ i, f i ((O i).value (c.val i))) = b})
    (i : Z.places) : (Z.fibre f b c).val i = c.val.val i.val := rfl

end ExceptionalSet
end Langlands.Endoscopy.Weighted.LangSubgroup.IndexedOrbits
