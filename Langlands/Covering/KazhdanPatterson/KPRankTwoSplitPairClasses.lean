import Langlands.Group.GL.Maps
import Langlands.GroupScheme.Rational.GeneralLinearCharacterMatrices
import Langlands.TraceFormula.GeneralLinearCompactClassFiniteness

noncomputable section
open Set
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.TraceFormula Langlands.JacquetLanglands
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)

/-- Distinct rational eigenvalues in a specified order. -/
abbrev RegularSplitPair (F : Type) [Field F] := {s : Fin 2 → Fˣ // Function.Injective s}

variable {F : Type} [Field F]
local notation "P" => RegularSplitPair F
local notation "D" => ConjClasses (RationalGL F 2)
local notation "δ" => diagonalMatrixUnits (n := Fin 2) F

def splitPairClass (s : P) : D := ConjClasses.mk (δ s.val)

def splitPairReverse (s : P) : P := ⟨s.val ∘ Fin.rev, s.property.comp Fin.revPerm.injective⟩

theorem splitPairReverse_ne (s : P) : splitPairReverse s ≠ s := by
  intro h
  have he : s.val 1 = s.val 0 := congrFun (congrArg Subtype.val h) 0
  exact (by decide : (1 : Fin 2) ≠ 0) (s.property he)

theorem splitPairClass_reverse (s : P) : splitPairClass (splitPairReverse s) = splitPairClass s := by
  symm
  apply ConjClasses.mk_eq_mk_iff_isConj.mpr
  refine isConj_iff.mpr ⟨Langlands.GeneralLinear.permutation 2 F Fin.revPerm, ?_⟩
  apply Units.ext
  ext i j
  rw [Langlands.GeneralLinear.permutation_conjugate_entry]
  simp only [diagonalMatrixUnits_val, Matrix.diagonal_apply, (Fin.revPerm⁻¹).injective.eq_iff]
  rfl

theorem splitPairClass_eq_iff (s t : P) :
    splitPairClass s = splitPairClass t ↔ s = t ∨ s = splitPairReverse t := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
    have h₁ := congrArg (fun x : RationalGL F 2 => x.val.trace) hg
    have h₂ := congrArg (fun x : RationalGL F 2 => x.val.det) hg
    simp only [Units.val_mul, Matrix.trace_units_conj, diagonalMatrixUnits_val,
      Matrix.trace_diagonal, Fin.sum_univ_two] at h₁
    simp only [Units.val_mul, Matrix.det_units_conj, diagonalMatrixUnits_val,
      Matrix.det_diagonal, Fin.prod_univ_two] at h₂
    have he : ((s.val 0 : F) - t.val 0) * ((s.val 0 : F) - t.val 1) = 0 := by
      linear_combination (s.val 0 : F) * h₁ - h₂
    rcases mul_eq_zero.mp he with he | he
    · have h₀ := sub_eq_zero.mp he
      rw [h₀] at h₁
      left
      apply Subtype.ext
      funext i
      fin_cases i
      · exact Units.ext h₀
      · exact Units.ext (add_left_cancel h₁)
    · have h₀ := sub_eq_zero.mp he
      rw [h₀, add_comm (t.val 0 : F)] at h₁
      right
      apply Subtype.ext
      funext i
      fin_cases i
      · exact Units.ext h₀
      · exact Units.ext (add_left_cancel h₁)
  · rintro (rfl | rfl)
    · rfl
    · exact splitPairClass_reverse _

theorem finite_splitPairClass_fibre (c : D) : (splitPairClass ⁻¹' {c}).Finite := by
  by_cases h : c ∈ Set.range splitPairClass
  · obtain ⟨s,rfl⟩ := h
    apply (Set.finite_singleton (splitPairReverse s) |>.insert s).subset
    intro t ht
    exact Set.mem_insert_iff.mpr ((splitPairClass_eq_iff t s).mp ht)
  · exact Set.finite_empty.subset fun s hs => (h ⟨s,hs⟩).elim

/-- All ordered regular pairs whose class lies in the specified finite set. -/
def splitPairsOver (S : Finset D) : Finset P :=
  (S.finite_toSet.preimage' (f := splitPairClass) (fun c _ => finite_splitPairClass_fibre c)).toFinset

theorem mem_splitPairsOver (S : Finset D) (s : P) :
    s ∈ splitPairsOver S ↔ splitPairClass s ∈ S := by
  simp [splitPairsOver]

/-- Sum once per regular split class by giving each ordering coefficient one half. -/
theorem sum_splitPairsOver (S : Finset D) (f : D → ℂ) :
    (∑ c ∈ S, f c) = (∑ c ∈ S with c ∉ Set.range splitPairClass, f c) +
      (∑ s ∈ splitPairsOver S, f (splitPairClass s)) / 2 := by
  have hm : ∀ s ∈ splitPairsOver S, splitPairClass s ∈ S := fun s => (mem_splitPairsOver S s).mp
  rw [← Finset.sum_fiberwise_of_maps_to' hm f, Finset.sum_filter, Finset.sum_div,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  by_cases h : c ∈ Set.range splitPairClass
  · obtain ⟨t,rfl⟩ := h
    have he : (splitPairsOver S).filter (fun s => splitPairClass s = splitPairClass t) =
        {t, splitPairReverse t} := by
      ext s
      rw [Finset.mem_filter, mem_splitPairsOver, and_iff_right_of_imp (fun he => he.symm ▸ hc),
        splitPairClass_eq_iff, Finset.mem_insert, Finset.mem_singleton]
    rw [ite_eq_right (not_not.mpr (Set.mem_range_self t)), he, Finset.sum_insert
      (by simpa using (splitPairReverse_ne t).symm), Finset.sum_singleton]
    ring
  · have he : (splitPairsOver S).filter (fun s => splitPairClass s = c) = ∅ := by
      exact Finset.eq_empty_of_forall_notMem fun s hs => h ⟨s,(Finset.mem_filter.mp hs).2⟩
    rw [ite_eq_left h, he, Finset.sum_empty, zero_div, add_zero]

end Langlands.KazhdanPatterson.RankTwoMoments
