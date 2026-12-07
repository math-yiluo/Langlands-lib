import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueStatement
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueDominance
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueClasses
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueTranspose
import Langlands.Representation.Archimedean.RealStandardEllipticCartanComparisonProof
import Langlands.Representation.Archimedean.RealStandardEllipticCartanReduction
import Langlands.Representation.Archimedean.RealInjectiveIntertwinerStages
import Langlands.Representation.Archimedean.RealCharacterCrossing

/-! # Uniqueness of the real Langlands quotient data -/

noncomputable section

open Finset
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.LocalFactor.Archimedean RealInducedStandardBound RealLeviChart RealLeviSlices
  RealTieClasses RealLanglandsDominance

private theorem flat_perm_of_class_perm : ∀ {c : ℕ} {dss ess : Fin c → List RealBlock},
    (∀ i, (dss i).Perm (ess i)) → (flat dss).Perm (flat ess)
  | 0, _, _, _ => List.Perm.refl _
  | c + 1, dss, ess, h => by
      rw [flat_succ, flat_succ]
      exact (h 0).append (flat_perm_of_class_perm fun i : Fin c => h i.succ)

private theorem twistBlock_injective (s : ℝ) : Function.Injective (twistBlock s) := by
  apply Function.LeftInverse.injective (g := twistBlock (-s))
  intro b
  cases b with
  | character d =>
    change RealBlock.character (RealJacquetFrobenius.charData d.parity
      ((d.exponent + (s : ℂ)) + ((-s : ℝ) : ℂ))) = .character d
    rw [Complex.ofReal_neg, add_neg_cancel_right, RealCharacterCrossing.charData_eta]
  | induced d =>
    change RealBlock.induced (characterOfParams d.weight
      ((d.exponent + (s : ℂ)) + ((-s : ℝ) : ℂ))) = .induced d
    rw [Complex.ofReal_neg, add_neg_cancel_right, characterOfParams_eta]

private theorem class_perm_of_twisted_perm {c : ℕ} {dss ess : Fin c → List RealBlock}
    (hs : sz dss = sz ess) (i : Fin c) (h : (cl dss i).Perm (cl ess i)) :
    (dss i).Perm (ess i) := by
  have hshift : shift dss i = shift ess i := by simp only [shift, hs]
  apply (List.map_perm_map_iff (twistBlock_injective (shift dss i))).mp
  simpa only [cl, RealLeviSlices.twist, ← hshift] using h

private theorem weight_pos_of_mem_cl {c : ℕ} {dss : Fin c → List RealBlock}
    (hpos : ∀ d : ComplexCharacterData, .induced d ∈ flat dss → 0 < d.weight)
    (i : Fin c) (d : ComplexCharacterData) (hd : .induced d ∈ cl dss i) :
    0 < d.weight := by
  change .induced d ∈ (dss i).map (twistBlock (shift dss i)) at hd
  obtain ⟨b, hb, he⟩ := List.mem_map.mp hd
  cases b with
  | character x => simp [twistBlock] at he
  | induced x =>
    cases he
    exact hpos x (mem_flat hb)

universe uV

/-- Two ordered positive-weight real standard data with a common irreducible
admissible quotient agree up to a permutation of the blocks. -/
theorem realLanglandsQuotientUnique : RealLanglandsQuotientUniqueStatement.{uV} := by
  intro n V _ _ ρ π ds es A B _ hirr _ hd he hordD hordE hwtD hwtE hA0 hA hB0 hB
  have hpos := positionExponent_eq_of_common_quotient hd he hordD hordE hirr hA0 hA hB0 hB
  obtain ⟨cD, dss, hflatD, hneD, heqD, hltD⟩ := exists_tieClasses ds hordD
  obtain ⟨cE, ess, hflatE, hneE, heqE, hltE⟩ := exists_tieClasses es hordE
  subst ds
  subst es
  have hnD : ∑ i, sz dss i = n := (realRank_flat dss).symm.trans hd
  have hnE : ∑ i, sz ess i = n := (realRank_flat ess).symm.trans he
  obtain ⟨hc, hsz⟩ := exists_eq_sz hnD hnE hpos (sz_pos hneD) (sz_pos hneE)
    (const_of_tieClasses heqD) (const_of_tieClasses heqE)
    (strict_of_tieClasses hltD) (strict_of_tieClasses hltE)
  subst cE
  have hs : sz dss = sz ess := funext hsz
  subst hnD
  apply flat_perm_of_class_perm
  intro i
  obtain ⟨e, heK, heLie⟩ := classDualEquiv_of_common_quotient rfl hs.symm
    heqD heqE hltD hltE hpos hirr hA0 hA hB0 hB i
  obtain ⟨f, hfK, hfLie⟩ := standardEquiv_of_zEquiv e heK heLie
  have hsizeE : sz ess i = sz dss i := (congrFun hs i).symm
  have hirrE : IsIrreducibleGKModule (realStandardRep (sz dss i) (cl ess i))
      (realStandardLie (sz dss i) (cl ess i)) := by
    rw [← hsizeE]
    exact irreducible_cl realTemperedStandardIrreducible heqE i
  have hf : IsRealStandardIntertwiner (sz dss i)
      (realStandardRep (sz dss i) (cl ess i)) (realStandardLie (sz dss i) (cl ess i))
      (cl dss i) f.toLinearMap :=
    InductionStages.isRealStandardIntertwiner_iff.mpr
      ⟨fun k x => hfK (InductionStages.toUnitary _ k) x, fun X x => hfLie (1 ⊗ₜ X) x⟩
  have hp := realStandardEllipticCartanReduction
    RealStandardEllipticCartan.realStandardEllipticCartanComparison (sz dss i) (cl dss i) (cl ess i)
    (realRank_cl dss i) ((realRank_cl ess i).trans hsizeE)
    (weight_pos_of_mem_cl hwtD i) (weight_pos_of_mem_cl hwtE i)
    (irreducible_cl realTemperedStandardIrreducible heqD i) hirrE f.toLinearMap hf f.bijective
  exact class_perm_of_twisted_perm hs i hp

end Langlands.Archimedean
