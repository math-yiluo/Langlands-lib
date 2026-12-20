import Langlands.Endoscopy.CoTempered.JacquetPacketA
import Langlands.Endoscopy.CoTempered.MixedPoints

/-! # Negative coordinates of the highly non-tempered standard module -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.JacquetHead
open Langlands.MoeglinWaldspurger MixedPoints
open Langlands.Endoscopy.Classification Parameter
open scoped Classical
universe l g r t v k i o h

variable {Λ : Type l}

/-- Coordinates on the line with origin `x` satisfying `2*(x+z) + n = 1`.
The parity test in `project` ensures that the division is exact. -/
def interval (n : ℕ) (z : ℤ) (s : HalfSegment Λ) : Interval :=
  let j := z + ((n : ℤ) + s.mid - (s.len : ℤ)) / 2
  ⟨j, j + ((s.len.val - 1 : ℕ) : ℤ), le_add_of_nonneg_right (Int.natCast_nonneg _)⟩

/-- The part of the opposite multisegment on the named cuspidal line
and in the congruence class of the distinguished exponent. -/
def project (S : StandardModules.{g,r,l} Λ) (line : Λ → Prop) (n : ℕ) (z : ℤ)
    (m : HalfMultisegment Λ) : Multisegment :=
  ((S.opposite m).filter fun s => line s.ρ ∧ ((n : ℤ) + s.mid - (s.len : ℤ)) % 2 = 0).map
    (interval n z)

variable (S : StandardModules.{g,r,l} Λ) (line : Λ → Prop) (z : ℤ)

theorem project_add (n : ℕ) (m m' : HalfMultisegment Λ) :
    project S line n z (m + m') = project S line n z m + project S line n z m' := by
  simp only [project, StandardModules.opposite, Multiset.map_add, Multiset.filter_add]

private theorem singles (ρ : Λ) (h : line (S.dual ρ)) (a b : ℕ+) (ha : a.val = 1) (k : ℕ) :
    project S line b z ((Multiset.range k).map (HalfSegment.translate ρ a b)) =
      (Multiset.range k).map (fun j : ℕ => point (z + j)) := by
  unfold project StandardModules.opposite
  rw [Multiset.map_map, Multiset.filter_eq_self.mpr, Multiset.map_map]
  · apply Multiset.map_congr rfl
    intro j _
    apply Interval.ext <;> simp only [Function.comp_apply, HalfSegment.translate, interval, point,
      ha] <;> omega
  · intro s hs
    obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp hs
    refine ⟨h,?_⟩
    simp only [Function.comp_apply, HalfSegment.translate, ha]
    omega

private theorem pairs (k : ℕ) :
    2 • (Multiset.range k).map (fun j : ℕ => point (z + j)) = doubled z k := by
  induction k generalizing z with
  | zero => simp [doubled]
  | succ k ih =>
    have hr : Multiset.range (k + 1) = 0 ::ₘ (Multiset.range k).map Nat.succ := by
      change ((List.range (k + 1) : List ℕ) : Multiset ℕ) = _
      rw [List.range_succ_eq_map]
      rfl
    rw [hr, Multiset.map_cons, Multiset.map_map, doubled, ← ih (z+1)]
    have e : (fun j : ℕ => point (z + j)) ∘ Nat.succ =
        fun j : ℕ => point (z + 1 + j) := by
      funext j
      apply congrArg point
      omega
    rw [e, Nat.cast_zero, add_zero, two_nsmul, two_nsmul]
    simp [Multiset.cons_add, Multiset.add_cons]

/-- At Deligne length one the added negative segments are precisely two
copies of each consecutive point, including the empty string for `b = 1`. -/
theorem project_hnt (m : HalfMultisegment Λ) (ρ : Λ) (h : line (S.dual ρ))
    (a b : ℕ+) (ha : a.val = 1) :
    project S line b z (m.hnt ρ a b) =
      project S line b z m + doubled z ((b : ℕ) / 2) := by
  rw [HalfMultisegment.hnt, HalfMultisegment.doubled, two_nsmul, project_add, project_add,
    singles S line z ρ h a b ha, ← two_nsmul, pairs]

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K}

/-- The inverse permutation, from tempered labels to the corresponding
co-tempered labels, agrees with the duality used to assign the packets. -/
def Action (D : B.Duality) (U : Equiv.Perm (TableIrr B)) : Prop :=
  ∀ H π, U.symm ⟨H,π⟩ = ⟨H,D.dual H π⟩

theorem preimage {I : InfinitesimalData.{t,v,k,h} B.C} {y : Key K}
    {D : B.Duality} {U : Equiv.Perm (TableIrr B)} (act : Action D U)
    {X : B.AubertRow I y} (assigned : X.Assigned D) (j : (B.packet y).Occ) :
    U.symm ⟨(B.P X.swap.original).group,
      (B.packet X.swap.original).label (assigned.choose.symm j)⟩ =
      ⟨(B.P y).group,(B.packet y).label j⟩ := by
  have he := assigned.choose_spec.1 (assigned.choose.symm j)
  rw [Equiv.apply_symm_apply] at he
  change (B.packet y).label j = D.dual _ (X.swap.old.label (assigned.choose.symm j)) at he
  rw [he, ← act]
  apply congrArg U.symm
  apply Sigma.ext (B.unique ((B.group_eq X.swap.original).trans (B.group_eq y).symm))
  exact (eqRec_heq _ _).symm

end Langlands.Endoscopy.CoTempered.JacquetHead
