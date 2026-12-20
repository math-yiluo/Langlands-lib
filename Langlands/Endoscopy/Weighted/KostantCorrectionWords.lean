import Langlands.Endoscopy.Weighted.KostantCorrection
import Langlands.LinearAlgebra.PositiveRootWord
import Langlands.LinearAlgebra.SimpleReflectionWords

/-! # Reduced expressions and correction roots -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.PositiveRootWord
open Langlands.LinearAlgebra.DominantTriangular Langlands.LinearAlgebra.WeylCharacter
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.Weighted.KostantTransition

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

local instance : p.rootDatum.IsReduced := p.isReduced

private theorem weight_word (L : List p.base.support) :
    RootPairing.Equiv.weightHom p.rootDatum (simpleWord p L).val = word p.base L := by
  induction L with
  | nil => exact map_one _
  | cons i L ih =>
    rw [word_cons, show simpleWord p (i :: L) =
      RootPairing.weylGroup.ofIdx p.rootDatum i * simpleWord p L by simp [simpleWord],
      Subgroup.coe_mul, map_mul, ih]
    rw [RootPairing.Equiv.weightHom_apply]
    exact congrArg (· * word p.base L) (RootPairing.Equiv.reflection_weightEquiv p.rootDatum i)

private theorem word_eq_iff (L : List p.base.support) (w : p.rootDatum.weylGroup) :
    simpleWord p L = w ↔ word p.base L = RootPairing.Equiv.weightHom p.rootDatum w.val := by
  rw [← weight_word, (RootPairing.Equiv.weightHom_injective _).eq_iff, Subtype.val_inj]

private theorem weight_mem (w : p.rootDatum.Aut) (hw : w ∈ p.rootDatum.weylGroup) :
    RootPairing.Equiv.weightHom p.rootDatum w ∈ reflectionGroup p.rootDatum := by
  induction hw using RootPairing.weylGroup.induction with
  | mem i =>
    rw [RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.reflection_weightEquiv]
    exact reflection_mem_reflectionGroup _ i
  | one => rw [map_one]; exact one_mem _
  | mul _ _ _ _ hu hv => rw [map_mul]; exact mul_mem hu hv

theorem reduced_exists (w : p.rootDatum.weylGroup) : ∃ L, IsReducedSimpleWord p w L := by
  obtain ⟨L, hL⟩ := exists_word_eq p.base (weight_mem p w.val w.property)
  have h : ∃ n, ∃ M, simpleWord p M = w ∧ M.length = n :=
    ⟨_, L, (word_eq_iff p L w).mpr hL, rfl⟩
  obtain ⟨M, hM, he⟩ := Nat.find_spec h
  exact ⟨M, hM, fun K hK => he ▸ Nat.find_min' h ⟨K, hK, rfl⟩⟩

theorem word_snoc (L : List p.base.support) (a : p.base.support) :
    simpleWord p (L ++ [a]) = simpleWord p L * RootPairing.weylGroup.ofIdx p.rootDatum a := by
  simp [simpleWord]

theorem reduced_snoc (L : List p.base.support) (a : p.base.support)
    (h : IsReducedSimpleWord p (simpleWord p (L ++ [a])) (L ++ [a])) :
    IsReducedSimpleWord p (simpleWord p L) L ∧
      p.base.IsPos ((simpleWord p L).val.indexEquiv a) := by
  constructor
  · refine ⟨rfl, fun K hK => ?_⟩
    have := h.2 (K ++ [a]) (by rw [word_snoc, word_snoc, hK])
    simpa using this
  · by_contra hn
    have hm : -(word p.base L (p.rootDatum.root a)) ∈ positiveCone p.rootDatum p.base := by
      rw [← weight_word]
      change -((simpleWord p L).val • p.rootDatum.root a) ∈ _
      rwa [← RootPairing.Equiv.root_indexEquiv_eq_smul, neg_root_mem_iff, ← isPos_iff_mem]
    obtain ⟨K, hlen, hK⟩ := exists_word_delete p.base L a hm
    have hle := h.2 K ((word_eq_iff _ _ _).mpr (by rw [weight_word, word_concat, hK]))
    simp only [List.length_append, List.length_singleton] at hle
    omega

private theorem roots_eq (w : p.rootDatum.weylGroup) :
    letI := Fintype.ofFinite p.rootIndex
    correctionRoots p w = inversionRoots p.rootDatum p.base w.val := by
  let := Fintype.ofFinite p.rootIndex
  ext i
  simp only [correctionRoots, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_inversionRoots, RootPairing.Base.isPos_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨j, hj, he⟩
    change w.val • p.rootDatum.root j = p.rootDatum.root i at he
    rw [← RootPairing.Equiv.root_indexEquiv_eq_smul] at he
    rw [← p.rootDatum.root.injective he, Equiv.symm_apply_apply]
    exact not_lt.mpr hj.le
  · intro hi
    refine ⟨w.val.indexEquiv.symm i, lt_of_le_of_ne (not_lt.mp hi)
      (p.base.height_ne_zero _), ?_⟩
    change w.val • p.rootDatum.root (w.val.indexEquiv.symm i) = p.rootDatum.root i
    rw [← RootPairing.Equiv.root_indexEquiv_eq_smul, Equiv.apply_symm_apply]

theorem roots_one : correctionRoots p 1 = ∅ := by
  rw [roots_eq]
  ext i
  simp

theorem roots_step (w : p.rootDatum.weylGroup) (a : p.base.support)
    (ha : p.base.IsPos (w.val.indexEquiv a)) :
    w.val.indexEquiv a ∉ correctionRoots p w ∧
    correctionRoots p (w * RootPairing.weylGroup.ofIdx p.rootDatum a) =
      insert (w.val.indexEquiv a) (correctionRoots p w) := by
  let := Fintype.ofFinite p.rootIndex
  rw [roots_eq, roots_eq]
  refine ⟨?_, inversionRoots_mul_simple _ _ _ _ ha⟩
  simp only [mem_inversionRoots, Equiv.symm_apply_apply, not_and, not_not]
  exact fun _ => p.base.isPos_of_mem_support a.property

end Langlands.Endoscopy.Weighted.KostantTransition
