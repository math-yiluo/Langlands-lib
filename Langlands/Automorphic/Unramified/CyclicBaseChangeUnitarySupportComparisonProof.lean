import Langlands.Automorphic.Unramified.CyclicReferencePair
import Langlands.Automorphic.Unramified.CyclicBaseChangeUnitarySupportComparisonReductionStatement
import Langlands.Automorphic.Unramified.CyclicBaseChangeLocalSupportComparison
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeSum
import Langlands.Correspondence.WeakCyclicBaseChangeSupportUnitarity

/-! # Cyclic base change comparison for unitary local supports

Proof of `IsobaricData.CyclicBaseChangeUnitarySupportComparisonFromLiftStatement`: the
cyclic base change comparison for unitary supports follows from the cuspidal cyclic lift with
two split supercuspidal places and the comparison of local supports of two weak base changes.
-/

noncomputable section

set_option autoImplicit false

universe uK uV uF uE uP uQ

namespace Langlands.Automorphic.IsobaricData

open Langlands.Henniart.Numerical Langlands.Correspondence
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic

/-- The multiset of a list bound along `f` is the sum of the values of `f` at the entries of
the list, indexed by positions. -/
theorem coe_bind_eq_sum_getElem {α β : Type*} (l : List α) (f : α → Multiset β) :
    (l : Multiset α).bind f = ∑ j : Fin l.length, f l[j.1] := by
  rw [Fin.sum_univ_fun_getElem]
  change ((l : Multiset α).map f).sum = _
  rw [Multiset.map_coe, Multiset.sum_coe]

/-- Weak base change of isobaric data indexed by a multiset, from weak base change of the
single constituents. -/
theorem isWeakBaseChangeOf_map {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E]
    [NumberField E] [Algebra F E] [CompactSpace (AdeleQuotient F)]
    [CompactSpace (AdeleQuotient E)] {ι : Type*} (s : Multiset ι)
    (a : ι → PositiveRankCuspidalClass F) (a' : ι → PositiveRankCuspidalClass E)
    (h : ∀ i ∈ s, IsWeakBaseChangeOf.{uF, uE, uP, uQ} (ofCuspidal (a' i)) (ofCuspidal (a i))) :
    IsWeakBaseChangeOf.{uF, uE, uP, uQ} (s.map a') (s.map a) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.map_zero]
    exact isWeakBaseChangeOf_zero
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, ← Multiset.singleton_add,
      ← Multiset.singleton_add]
    exact (h i (Multiset.mem_cons_self i s)).add
      (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

set_option maxHeartbeats 1000000 in
/-- **Cyclic base change comparison for unitary supports**, from the cuspidal cyclic lift
with two split supercuspidal places and the comparison of local supports of two weak base
changes. Every occurrence `⟨k, π⟩` of the lower support `sF` is the local support at `v` of a
unitarizable cuspidal class `T` over `F` with a unitarizable weak base change `U` over `E`
of local support `Ch k π` at `w` (`Unramified.exists_referencePair`). The sums `B` of the
classes `T` and `D` of the classes `U` are unitary isobaric data, `D` is a weak base change
of `B`, and their supports are `sF` and the sum of the `Ch k π`, which is unitary. The
comparison of local supports applied to `DF`, `B`, `DE`, `D` identifies `sE` with that sum,
and `localSupportLattice_bind` gives the lattice identity. -/
theorem cyclicBaseChangeUnitarySupportComparison_of_cuspidalLift :
    CyclicBaseChangeUnitarySupportComparisonFromLiftStatement.{uK, uV, uP} := by
  classical
  intro hLift hSupp p _ S Ch hW hcert F E _ _ _ _ _ _ _ _ _ _ hdeg DF DE hDF hDE hweak v w hw
    hpF hpE αF αE hα sF sE hsF hsE huF huE
  obtain ⟨l, rfl⟩ : ∃ l : List (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} S.base
      r.succPNat), (l : Multiset _) = sF := ⟨sF.toList, Multiset.coe_toList sF⟩
  have hx := (isUnitarySupport_iff S.base (l : Multiset _)).mp huF
  have href := fun j : Fin l.length =>
    Unramified.exists_referencePair.{uK, uV, uP} S hW hcert hLift hdeg w hw hpF hpE αF αE hα
      (l[j.1]).1 (l[j.1]).2 (hx _ (Multiset.mem_coe.mpr (List.getElem_mem j.isLt)))
  choose T U ρF ρE hTu hUu hTU hTF hρF hUE hρE hChu using href
  let a : Fin l.length → PositiveRankCuspidalClass F :=
    fun j => PositiveRankCuspidalClass.ofFixedRank (T j).isoClass
  let a' : Fin l.length → PositiveRankCuspidalClass E :=
    fun j => PositiveRankCuspidalClass.ofFixedRank (U j).isoClass
  let B : IsobaricData F := Finset.univ.val.map a
  let D : IsobaricData E := Finset.univ.val.map a'
  have hsum : (l : Multiset _) = ∑ j : Fin l.length, ({l[j.1]} : Multiset _) := by
    rw [Fin.sum_univ_fun_getElem l fun x => ({x} : Multiset _), ← Multiset.sum_coe,
      ← Multiset.map_coe, Multiset.sum_map_singleton]
  have hB : B.HasLocalSupercuspidalSupport.{0, uP, uK, uV}
      v hpF S.base αF (l : Multiset _) :=
    ⟨l.length, a, rfl, ρF, fun j => {l[j.1]}, hTF,
      fun j => by rw [Multiset.map_singleton]; exact hρF j, hsum⟩
  have hD : D.HasLocalSupercuspidalSupport.{0, uP, uK, uV}
      w.1 hpE S.top αE (∑ j : Fin l.length, Ch (l[j.1]).1 (l[j.1]).2) :=
    ⟨l.length, a', rfl, ρE, fun j => Ch (l[j.1]).1 (l[j.1]).2, hUE, hρE, rfl⟩
  have hBu : B.IsUnitary := by
    intro c hc
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hc
    exact hTu j
  have hDu : D.IsUnitary := by
    intro c hc
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp hc
    exact hUu j
  have hDB : IsWeakBaseChangeOf.{0, 0, uP, uP} D B :=
    isWeakBaseChangeOf_map _ a a' fun j _ =>
      (isWeakBaseChangeOf_ofCuspidal_iff (U j).isoClass (T j).isoClass).mpr (hTU j)
  have huD : IsUnitarySupport S.top (∑ j : Fin l.length, Ch (l[j.1]).1 (l[j.1]).2) := by
    refine (isUnitarySupport_iff S.top _).mpr fun y hy => ?_
    obtain ⟨j, -, hj⟩ := Multiset.mem_sum.mp hy
    exact hChu j y hj
  have hE := hSupp F E DF B DE D hDF hBu hDE hDu
    hweak hDB v w hw p S.base S.top hpF hpE αF αE (l : Multiset _) (l : Multiset _) sE
    (∑ j : Fin l.length, Ch (l[j.1]).1 (l[j.1]).2) hsF hB hsE hD huF huF huE huD rfl
  rw [localSupportLattice_bind S Ch (l : Multiset _), hE, coe_bind_eq_sum_getElem]

end Langlands.Automorphic.IsobaricData
