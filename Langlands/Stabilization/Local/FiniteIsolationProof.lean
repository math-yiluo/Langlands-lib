import Langlands.Stabilization.Local.FiniteIsolation

/-! # Isolating a row in the transferred epsilon sum -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.FiniteEpsilon

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicInduction Weighted PadicKey Family
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}

private theorem mismatch_zero (proj : SharpConstant.Statement) (sp : SharpProjectionStatement.{0,0})
    {d r : S.Point} {f : S.Test} {i : ↥V} (h : Mismatch d r f i) :
    c r i (f i) = 0 := by
  obtain ⟨U, W, e, e', ξ, s, g, align, lifts, link, _, reads, ne, htest⟩ := h
  change auxiliaryValue ((S.C i).E.levi (r.e i)).pair (r.p i)
    ((S.A i).L.constant S.laws (f i).val) = 0
  rw [htest, ((proj sp _ S.laws U W align).2 lifts ξ _ link s g e').2 _ reads (r.p i),
    ite_eq_right ne]

private theorem single_zero (tensor : Statement) (aux : AlmostAuxiliaryRestriction.{0})
    (f : S.Test) (T : Expansion S) (x : T.J) (i : ↥V) (hi : c (T.row x) i (f i) = 0) :
    T.term f x = T.a x * (defect (T.row x) i (f i) *
      ∏ j ∈ Finset.univ.erase i, c (T.row x) j (f j)) := by
  obtain ⟨base, slot, _⟩ := tensor aux S (T.row x)
  have vanish : (∏ j, c (T.row x) j (f j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hi
  rw [Expansion.term, base f, vanish, mul_zero, add_zero, Family.total, LinearMap.sum_apply,
    map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), slot i]
  intro j _ hji
  rw [slot j, Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hji, Finset.mem_univ i⟩) hi,
    mul_zero]

private theorem isolate (proj : SharpConstant.Statement) (sp : SharpProjectionStatement.{0,0})
    (tensor : Statement) (aux : AlmostAuxiliaryRestriction.{0})
    (f : S.Test) (T : Expansion S) (x : T.J) (sep : T.Separates f x) :
    T.sum f = T.term f x := by
  apply Finset.sum_eq_single_of_mem x sep.1
  intro y hy hne
  have two : ∃ i j, i ≠ j ∧ c (T.row y) i (f i) = 0 ∧ c (T.row y) j (f j) = 0 := by
    rcases sep.2 y hy hne with h | ⟨i, j, hij, hi, hj⟩
    · exact h
    exact ⟨i, j, hij, mismatch_zero proj sp hi, mismatch_zero proj sp hj⟩
  obtain ⟨i, j, hij, hi, hj⟩ := two
  rw [single_zero tensor aux f T y i hi,
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) hj,
    mul_zero, mul_zero]

theorem finiteIsolation : IsolationStatement := by
  intro proj sp tensor aux criterion F _ _ G M _ _ _ _ D E R V S
  have reduction (f : S.Test) (T : Expansion S) (x : T.J) (sep : T.Separates f x) :
      T.sum f = T.term f x ∧ ∀ i, c (T.row x) i (f i) = 0 →
        T.sum f = T.a x * (defect (T.row x) i (f i) *
          ∏ j ∈ Finset.univ.erase i, c (T.row x) j (f j)) := by
    have h := isolate proj sp tensor aux f T x sep
    exact ⟨h, fun i hi => h.trans (single_zero tensor aux f T x i hi)⟩
  refine ⟨reduction, ?_⟩
  intro i Q X
  have ker (e : (S.C i).E.Idx) :
      reached S i e ⊆ kernelLocus (S.C i) Q X S.laws ((S.C i).E.levi e).pair := by
    intro p hp g hg
    obtain ⟨f, T, x, hf, _, sep, ha, hc, hsum, he, heq⟩ := hp g
    subst g e p
    have hi : c (T.row x) i (f i) = 0 := hg
    have hz := (reduction f T x sep).2 i hi
    rw [hsum] at hz
    have nz : (∏ j ∈ Finset.univ.erase i, c (T.row x) j (f j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => hc j (Finset.mem_erase.mp hj).1
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hz.symm).resolve_left ha)).resolve_right nz
  refine ⟨ker, ?_⟩
  intro loc dense
  have h := criterion (S.C i) Q X S.laws loc
  exact h.2.1 (h.1.mpr fun e => (dense e).mono (ker e))

end Langlands.Stabilization.Local.FiniteEpsilon
