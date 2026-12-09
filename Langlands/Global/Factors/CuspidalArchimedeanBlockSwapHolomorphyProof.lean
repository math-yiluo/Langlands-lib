import Langlands.Automorphic.CuspidalArchimedeanStandardGenericProof
import Langlands.Global.Factors.CuspidalArchimedeanBlockSwapHolomorphyStatement
import Langlands.Representation.Archimedean.ComplexUnitaryGenericExponentBoundProof
import Langlands.Representation.Archimedean.RealGenericStandardUnitaryClassificationProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentQuotientSelf

/-!
# Cuspidal specialization of archimedean unitary holomorphy

The local models admit products of real twists of unitary discrete series with
absolute exponents less than one half. Each discrete series is its own singleton
segment quotient. A common positive margin then gives the normalized block swap
from the archimedean form of Mœglin and Waldspurger's Proposition I.10.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Automorphic Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.GeneralLinear Langlands.NormalizedIntertwining.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.LeviTensor

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A product of discrete-series blocks at real twists of absolute value less than one half. -/
private def HasDiscreteSeriesProduct {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜]
    (S : ParameterSystem 𝕜) {n : ℕ} (b : Block 𝕜 n) : Prop :=
  ∃ (C : BlockShape n) (J : Blocks 𝕜 C) (v : Fin C.length → ℝ),
    IsProductPresentation b C J v ∧
      ∀ l, |v l| < 1 / 2 ∧ (J l).IsIrreducibleAdmissible ∧
        ∃ t, IsDiscreteSeriesBlock S (J l) t

private theorem realUnitaryInducingData_twist {es : List RealBlock}
    (h : IsRealGenericUnitaryInducingData es) {x : RealBlock} (hx : x ∈ es) :
    ∃ (y : RealBlock) (v : ℝ), IsRealUnitaryDiscreteBlock y ∧
      |v| < 1 / 2 ∧ RealComplexTwist.realBlockComplexTwist (v : ℂ) y = x := by
  obtain ⟨factors, rfl, hfactors⟩ := h
  obtain ⟨factor, hfactor, hx⟩ := List.mem_flatten.mp hx
  obtain ⟨y, hy, rfl | ⟨v, hv, hv', rfl⟩⟩ := hfactors factor hfactor
  · have hxy := List.mem_singleton.mp hx
    subst x
    refine ⟨y, 0, hy, by norm_num, ?_⟩
    cases y <;> simp [RealComplexTwist.realBlockComplexTwist,
      RealCharacterCrossing.charData_eta, characterOfParams_eta]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact ⟨y, v, hy, (abs_of_pos hv).trans_lt hv',
        congrFun (RealComplexTwist.realBlockComplexTwist_ofReal v) y⟩
    · exact ⟨y, -v, hy, by rwa [abs_neg, abs_of_pos hv],
        congrFun (RealComplexTwist.realBlockComplexTwist_ofReal (-v)) y⟩

private theorem realStandard_discreteSeriesProduct (n : ℕ) (ds : List RealBlock)
    (hrank : realRank ds = n) (hI : (realStandardBlock n ds).IsIrreducibleAdmissible)
    (hU : realParameterSystem.IsUnitarizable (realStandardBlock n ds)) :
    HasDiscreteSeriesProduct realParameterSystem (realStandardBlock n ds) := by
  obtain ⟨es, hes, heRank, A, hAi, hA⟩ :=
    realGenericStandardUnitaryClassification n ds hrank hI.1 hU
  change IsRealStandardIntertwiner n (realStandardRep n ds) (realStandardLie n ds) es A at hA
  let _ := realStandardNontrivial n es heRank
  have hA0 : A ≠ 0 := by
    obtain ⟨f, hf⟩ := exists_ne (0 : kFiniteFunctions (realStandardModule n es) (unitaryCompact ℝ n))
    intro hzero
    exact hf (hAi (by simp [hzero]))
  have hAs := hA.surjective hI.1 hA0
  choose y v hy hv htw using
    fun i : Fin es.length => realUnitaryInducingData_twist hes (List.get_mem es i)
  let C : BlockShape n :=
    { length := es.length
      size i := (y i).rank
      positive := RealCartanBlockLayout.blockSizes_pos y
      sum_eq := by
        have hby (i : Fin es.length) : (y i).rank = (es.get i).rank := by
          rw [← htw i, RealComplexTwist.realBlockComplexTwist_rank]
        simp only [hby]
        rw [← RealCartanBlockLayout.realRank_ofFn, List.ofFn_get]
        exact heRank }
  let J : Blocks ℝ C := fun i => realStandardBlock (y i).rank [y i]
  have hJ (i : Fin C.length) : (J i).IsIrreducibleAdmissible :=
    isIrreducibleAdmissible_realStandardBlock_singleton (y i)
  have hparam (i : Fin C.length) : IsRealLanglandsParameter (J i) [y i] := by
    apply isRealLanglandsParameter_realStandardBlock_singleton
    intro d hd
    have hpos := (hy i).2
    rwa [hd] at hpos
  have hlist : es = realTwistedList y (fun i => (v i : ℂ)) := by
    simp only [realTwistedList, htw, List.ofFn_get]
  obtain ⟨e, he⟩ := exists_realInducedEquiv J (fun i => (v i : ℂ)) y hJ hparam es hlist
  obtain ⟨heK, heL⟩ := HarishChandraPair.mem_coefficientIntertwiners.mp
    (symm_mem_coefficientIntertwiners e he)
  refine ⟨C, J, v, ⟨A.comp e.symm.toLinearMap, ?_,
    ⟨hAi.comp e.symm.injective, hAs.comp e.symm.surjective⟩⟩, ?_⟩
  · exact HarishChandraPair.mem_coefficientIntertwiners.mpr
      ⟨fun k w => (congrArg A (heK k w)).trans (hA.map_realStandardRep k (e.symm w)),
        fun X w => (congrArg A (heL X w)).trans (hA.map_realStandardLie X (e.symm w))⟩
  · exact fun i => ⟨hv i, hJ i, _, y i, hparam i, hy i, rfl⟩

private theorem complexStandard_discreteSeriesProduct (n : ℕ) (ds : List ComplexCharacterData)
    (hn : 0 < n) (hlen : ds.length = n)
    (hI : (complexStandardBlock n ds hn hlen).IsIrreducibleAdmissible)
    (hG : IsComplexGenericGKModule n (complexStandardLie n ds))
    (hU : complexParameterSystem.IsUnitarizable (complexStandardBlock n ds hn hlen)) :
    HasDiscreteSeriesProduct complexParameterSystem (complexStandardBlock n ds hn hlen) := by
  subst n
  have hbound := complexUnitaryGenericExponentBound ds.length _
    (complexStandardRep ds.length ds) (complexStandardLie ds.length ds) ds
    (isComplexGKModule_complexStandardModule ds.length ds) hI.1 hI.2 hG hU
    ⟨rfl, LinearMap.id, Function.injective_id, isComplexStandardIntertwining_id _ _⟩
  let C := BlockShape.singletons ds.length
  let v : Fin C.length → ℝ := fun i => (ds.get i).exponent.re
  let y : Fin C.length → ComplexCharacterData := fun i =>
    characterOfParams (ds.get i).weight ((ds.get i).exponent - (v i : ℂ))
  let J : Blocks ℂ C := fun i => complexStandardBlock 1 [y i] Nat.one_pos rfl
  have hJ (i : Fin C.length) : (J i).IsIrreducibleAdmissible :=
    isIrreducibleAdmissible_complexStandardBlock_singleton (y i)
  have hparam (i : Fin C.length) : IsComplexLanglandsParameter (J i) [y i] :=
    isComplexLanglandsParameter_complexStandardBlock_singleton (y i)
  have hdisc (i : Fin C.length) : complexParameterSystem.IsDiscrete (y i) := by
    change (y i).exponent.re = 0
    simp [y, v, Complex.sub_re]
  have hlist : ds = complexTwistedList y (fun i => (v i : ℂ)) := by
    simp only [complexTwistedList, y, characterOfParams_weight, characterOfParams_exponent,
      sub_add_cancel, characterOfParams_eta]
    exact (List.ofFn_get ds).symm
  obtain ⟨e, he⟩ := exists_complexInducedEquiv J (fun i => (v i : ℂ)) y hJ hparam ds hlist
  exact ⟨C, J, v, ⟨e.symm.toLinearMap, symm_mem_coefficientIntertwiners e he, e.symm.bijective⟩,
    fun i => ⟨hbound (ds.get i) (List.get_mem ds i), hJ i, _, y i, hparam i, hdisc i, rfl⟩⟩

private theorem swap_holomorphy_of_discreteSeriesProducts {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜]
    {S : ParameterSystem 𝕜} (hMW : UnitaryHolomorphyFor 𝕜 S) {r t : ℕ}
    (π : Blocks 𝕜 (blockShape r t))
    (hI : ∀ j, (π j).IsIrreducibleAdmissible ∧ S.IsUnitarizable (π j))
    (hP : ∀ j, HasDiscreteSeriesProduct S (π j)) :
    let τ := Equiv.swap (0 : Fin 2) 1
    ∃ ε : ℝ, 0 < ε ∧ ∀ (a : 𝕜ˣ) (s : Fin 2 → ℂ), -ε < (s 0 - s 1).re →
      IsNormalizedHolomorphicAt S a τ π s ∧
        ∀ A, IsNormalizedValue S a τ π s A → A ≠ 0 := by
  classical
  choose C J v hp hd using hP
  let margin (i : Σ j : Fin 2, Fin (C j).length) : ℝ := 1 - 2 * |v i.1 i.2|
  let M := insert 1 (Finset.univ.image margin)
  have hM : M.Nonempty := Finset.insert_nonempty _ _
  let ε := M.inf' hM id
  have hε : 0 < ε := by
    apply (Finset.lt_inf'_iff hM).mpr
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact zero_lt_one
    · obtain ⟨⟨j, l⟩, _, rfl⟩ := Finset.mem_image.mp hx
      have h := (hd j l).1
      change 0 < 1 - 2 * |v j l|
      linarith
  have hε₁ : ε ≤ 1 := Finset.inf'_le id (Finset.mem_insert_self _ _)
  have hεv (j : Fin 2) (l : Fin (C j).length) : ε ≤ 1 - 2 * |v j l| :=
    Finset.inf'_le id
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem margin (Finset.mem_univ ⟨j, l⟩)))
  refine ⟨ε, hε, fun a s hs => hMW a _ _ π hI ε hε₁ ?_ _ s ?_⟩
  · intro j
    refine ⟨C j, J j, v j, hp j, fun l => ?_⟩
    obtain ⟨hv, hJ, t, ht⟩ := hd j l
    exact ⟨hv, hεv j l, (C j).size l, 0, (C j).positive l, by simp, J j l, t, hJ, ht,
      isSegmentQuotient_self_zero (J j l) hJ ((C j).positive l) (by simp)⟩
  · intro i j hij
    change i.val < j.val at hij
    have hj : j.val < 2 := j.isLt
    have hi' : i = (0 : Fin 2) := Fin.ext (by
      change i.val = 0
      omega)
    have hj' : j = (1 : Fin 2) := Fin.ext (by
      change j.val = 1
      omega)
    simpa only [hi', hj'] using hs

/-- The real and complex cuspidal standard blocks satisfy the hypotheses for the
archimedean unitary holomorphy statement with a strictly positive margin. -/
theorem cuspidalArchimedeanBlockSwapHolomorphy :
    CuspidalArchimedeanBlockSwapHolomorphyStatement.{u} := by
  intro hMW F _ _ _ r t T T' hT hT'
  have hU := cuspidalArchimedeanStandardUnitarizable F r T hT
  have hU' := cuspidalArchimedeanStandardUnitarizable F t T' hT'
  constructor
  · intro v ds ds' hp hp'
    have hI := T.isIrreducibleAdmissible_realStandardBlock v hp
    have hI' := T'.isIrreducibleAdmissible_realStandardBlock v hp'
    have hR := hU.1 v ds hp
    have hR' := hU'.1 v ds' hp'
    apply swap_holomorphy_of_discreteSeriesProducts hMW.1
    · intro j
      fin_cases j
      · exact ⟨hI, hR⟩
      · exact ⟨hI', hR'⟩
    · intro j
      fin_cases j
      · exact realStandard_discreteSeriesProduct (r + 1) ds hp.1 hI hR
      · exact realStandard_discreteSeriesProduct (t + 1) ds' hp'.1 hI' hR'
  · intro v ds ds' hp hp'
    have hI := T.isIrreducibleAdmissible_complexStandardBlock v hp
    have hI' := T'.isIrreducibleAdmissible_complexStandardBlock v hp'
    have hC := hU.2 v ds hp
    have hC' := hU'.2 v ds' hp'
    have hG := isComplexGeneric_of_hasComplexPlaceParameter T hp
    have hG' := isComplexGeneric_of_hasComplexPlaceParameter T' hp'
    apply swap_holomorphy_of_discreteSeriesProducts hMW.2
    · intro j
      fin_cases j
      · exact ⟨hI, hC⟩
      · exact ⟨hI', hC'⟩
    · intro j
      fin_cases j
      · exact complexStandard_discreteSeriesProduct (r + 1) ds (Nat.succ_pos r)
          hp.1 hI hG hC
      · exact complexStandard_discreteSeriesProduct (t + 1) ds' (Nat.succ_pos t)
          hp'.1 hI' hG' hC'

end Langlands.Global.CuspidalPairEisenstein
