import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangePairMatchingStatement
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalConstituentsStatement
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeDualFamily
import Langlands.Automorphic.Unramified.LocalConstituentPairCount
import Langlands.Automorphic.Unramified.PairedCuspidalLocalComparisons
import Langlands.Automorphic.Unramified.PairFamilyGammaOrderProof
import Langlands.Global.Factors.CuspidalPairGlobalFunctionalEquationProof
import Langlands.Global.Arithmetic.CyclicNormKernelCharacterProof

/-! # The finite constituent comparison from cuspidal pair equations -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe uF uE uP uQ uA uB uC uD

namespace Langlands.Automorphic.Unramified

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.CuspidalPairFunctionalEquation Langlands.Global.FunctionalEquationComparison
open Langlands.Global.HeckeFunctionalEquation
open PairedCuspidalPresentation
open scoped Classical

section Counts

variable {F : Type uF} [Field F] [NumberField F]

/-- The lower local count of pairs agreeing after each of the prescribed twists. -/
def countTwistedLocalConstituentPairs {K : Type*} [Fintype K] {v : FinitePlace F}
    (η : K → HeckeCharacter F) (hη : ∀ a, (η a).HasFiniteOrder)
    (A B : Multiset (FiniteLocalConstituentClass v)) : ℤ :=
  ∑ a, countLocalConstituentPairs (A.map (twistLocalConstituent v (η a) (hη a))) B

private theorem countTwistedLocalConstituentPairs_of_families
    {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] {v : FinitePlace F}
    (η : K → HeckeCharacter F) (hη : ∀ a, (η a).HasFiniteOrder)
    (a : I → FiniteLocalConstituentClass v) (b : J → FiniteLocalConstituentClass v) :
    countTwistedLocalConstituentPairs η hη (Finset.univ.val.map a) (Finset.univ.val.map b) =
      ∑ p : (I × J) × K,
        if twistLocalConstituent v (η p.2) (hη p.2) (a p.1.1) = b p.1.2 then 1 else 0 := by
  let term (i : I) (j : J) (k : K) : ℤ :=
    if twistLocalConstituent v (η k) (hη k) (a i) = b j then 1 else 0
  simp only [countTwistedLocalConstituentPairs, Multiset.map_map, countLocalConstituentPairs_of_families]
  change (∑ k, ∑ i, ∑ j, term i j k) = ∑ p : (I × J) × K, term p.1.1 p.1.2 p.2
  calc
    (∑ k, ∑ i, ∑ j, term i j k) = ∑ k, ∑ p : I × J, term p.1 p.2 k :=
      Finset.sum_congr rfl fun k _ => (Fintype.sum_prod_type' fun i j => term i j k).symm
    _ = ∑ p : I × J, ∑ k, term p.1 p.2 k := Finset.sum_comm
    _ = ∑ p : (I × J) × K, term p.1.1 p.1.2 p.2 :=
      (Fintype.sum_prod_type' fun (p : I × J) (k : K) => term p.1 p.2 k).symm

private theorem component_supercuspidal [CompactSpace (AdeleQuotient F)] {r : ℕ}
    (X : PairedCuspidalPresentation.{uF, uP} F r) (v : FinitePlace F)
    (hX : X.T.isoClass.HasSupercuspidalComponent.{uF, uA} v) :
    (X.P.localComponent v).IsSupercuspidal := by
  obtain ⟨R, hR⟩ := (CuspidalOperatorRealization.IsoClass.hasSupercuspidalComponent_iff X.T v).mp hX
  exact hR.of_isoClass_eq (R.localComponent_isoClass_eq X.P v hR.choose (X.hP v).1)

end Counts

section Transfer

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)]
  [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]

variable (hEuler : IsobaricWeakBaseChangePairMatchingStatement.{uF, uE, uP, uQ, uP, uQ, 0, 0, 0, 0})
variable (hF : ∀ {r t : ℕ}, ∀ D : AutomorphicTwistSetup.{uF, uP} (standardGlobalAdditiveCharacter F) r t,
    D.HasEngineInputs)
variable (hE : ∀ {r t : ℕ}, ∀ D : AutomorphicTwistSetup.{uE, uQ} (standardGlobalAdditiveCharacter E) r t,
    D.HasEngineInputs)

include hEuler hF hE

set_option maxHeartbeats 2600000 in
/-- The lower count of twisted equivalent pairs equals the upper ordinary count at a
unique place, for two supplied weak transfers with unitary supercuspidal constituents. -/
theorem countLocalConstituentPairs_weakBaseChange
    (A B : IsobaricData F) (C D : IsobaricData E)
    (hAu : A.IsUnitary) (hBu : B.IsUnitary) (hCu : C.IsUnitary) (hDu : D.IsUnitary)
    (hCA : C.IsWeakBaseChangeOf.{uF, uE, uP, uQ} A) (hDB : D.IsWeakBaseChangeOf.{uF, uE, uP, uQ} B)
    (v : FinitePlace F) (w : FinitePlacesAbove E v) (hw : ∀ w', w' = w)
    (hAs : ∀ c ∈ A, c.2.HasSupercuspidalComponent.{uF, uA} v)
    (hBs : ∀ c ∈ B, c.2.HasSupercuspidalComponent.{uF, uB} v)
    (hCs : ∀ c ∈ C, c.2.HasSupercuspidalComponent.{uE, uC} w.1)
    (hDs : ∀ c ∈ D, c.2.HasSupercuspidalComponent.{uE, uD} w.1)
    (κ : HeckeCharacter F) (hκ : κ.HasNormKernel E) :
    let η (i : Fin (Module.finrank F E)) := κ ^ (i : ℕ)
    let hη (i : Fin (Module.finrank F E)) : (η i).HasFiniteOrder :=
      HeckeCharacter.IsTrivialOnNorm.hasFiniteOrder E (by
        intro x
        rw [ContinuousMonoidHom.pow_apply, hκ.isTrivialOnNorm x, one_pow])
    countTwistedLocalConstituentPairs η hη (A.localConstituentsAt v) (B.localConstituentsAt v) =
      countLocalConstituentPairs (C.localConstituentsAt w.1) (D.localConstituentsAt w.1) := by
  intro η hη
  have hFirst := hCA
  obtain ⟨_, sA, sC, hsA, hsC, _⟩ := hCA
  obtain ⟨hDB_rank, sB, sD, hsB, hsD, hSpectraDB⟩ := hDB
  obtain ⟨iA, r, X, hX, hXs⟩ := exists_of_attached hAu hsA
  obtain ⟨iB, t, Y, hY, hYs⟩ := exists_of_attached hBu hsB
  obtain ⟨iC, m, U, hU, hUs⟩ := exists_of_attached hCu hsC
  obtain ⟨iD, n, V, hV, hVs⟩ := exists_of_attached hDu hsD
  let P (p : Fin iA × Fin iB) := (X p.1).pairSetup (Y p.2).dual
  let Q (q : Fin iC × Fin iD) := (U q.1).pairSetup (V q.2).dual
  let Dlow (p : (Fin iA × Fin iB) × Fin (Module.finrank F E)) := P p.1
  have hFirst' : (classData U).IsWeakBaseChangeOf.{uF, uE, uP, uQ} (classData X) := by
    rw [hX, hU]
    exact hFirst
  have hSecond' := dualFamily_isWeakBaseChangeOf Y V hY hV hDB_rank sB sD hYs hVs hSpectraDB
  have hMatch := hEuler F E (Fin iA) (Fin iB) (Fin iC) (Fin iD) κ hκ
    (fun i => (X i).T.isoClass) (fun j => (Y j).Td.isoClass)
    (fun k => (U k).T.isoClass) (fun l => (V l).Td.isoClass) P Q
    (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩) hFirst' hSecond'
  have hOne : (1 : HeckeCharacter F).HasPrescribedInfinityComponent 1 := by
    apply DFunLike.ext
    intro x
    rfl
  have hOrder := pairRankFamilyGammaOrder (fun p => (Dlow p).initialTwist (η p.2))
    (fun _ => 1) Q (fun _ => hF _) (fun _ => hE _) (fun _ => hOne) hMatch.initialTwist v 0
  let : Unique (FinitePlacesAbove E v) := ⟨⟨w⟩, hw⟩
  rw [Fintype.sum_unique (ι := FinitePlacesAbove E v)] at hOrder
  have hdefault : (default : FinitePlacesAbove E v) = w := rfl
  rw [hdefault] at hOrder
  simp only [AutomorphicTwistSetup.localFactors_initialTwist_one] at hOrder
  have hXv (i : Fin iA) : ((X i).P.localComponent v).IsSupercuspidal :=
    component_supercuspidal (X i) v (hAs (X i).constituent (by
      rw [← hX]
      exact Multiset.mem_map_of_mem (fun j => (X j).constituent) (Finset.mem_univ_val i)))
  have hYv (i : Fin iB) : ((Y i).P.localComponent v).IsSupercuspidal :=
    component_supercuspidal (Y i) v (hBs (Y i).constituent (by
      rw [← hY]
      exact Multiset.mem_map_of_mem (fun j => (Y j).constituent) (Finset.mem_univ_val i)))
  have hUw (i : Fin iC) : ((U i).P.localComponent w.1).IsSupercuspidal :=
    component_supercuspidal (U i) w.1 (hCs (U i).constituent (by
      rw [← hU]
      exact Multiset.mem_map_of_mem (fun j => (U j).constituent) (Finset.mem_univ_val i)))
  have hVw (i : Fin iD) : ((V i).P.localComponent w.1).IsSupercuspidal :=
    component_supercuspidal (V i) w.1 (hDs (V i).constituent (by
      rw [← hV]
      exact Multiset.mem_map_of_mem (fun j => (V j).constituent) (Finset.mem_univ_val i)))
  let L (p : (Fin iA × Fin iB) × Fin (Module.finrank F E)) : ℤ :=
    if twistLocalConstituent v (η p.2) (hη p.2) ((X p.1.1).localLabel v) =
        (Y p.1.2).localLabel v then 1 else 0
  let R (p : Fin iC × Fin iD) : ℤ :=
    if (U p.1).localLabel w.1 = (V p.2).localLabel w.1 then 1 else 0
  have hL (p : (Fin iA × Fin iB) × Fin (Module.finrank F E)) :
      meromorphicOrderAt ((Dlow p).localFactors (η p.2) (.inr v)).gamma 0 = (L p : WithTop ℤ) := by
    refine (localPairGammaOrder (X p.1.1) (Y p.1.2) v (η p.2) (hη p.2) (hXv p.1.1)
      (hYv p.1.2)).trans ?_
    simp only [L]
    split_ifs <;> simp
  have hR (p : Fin iC × Fin iD) :
      meromorphicOrderAt ((Q p).localFactors 1 (.inr w.1)).gamma 0 = (R p : WithTop ℤ) := by
    have h := localPairGammaOrder (U p.1) (V p.2) w.1 1 HeckeCharacter.hasFiniteOrder_one
      (hUw p.1) (hVw p.2)
    simp only [twistLocalConstituent_one] at h
    refine h.trans ?_
    simp only [R]
    split_ifs <;> simp
  have hInt : (∑ p, L p) = ∑ p, R p := by
    apply WithTop.coe_injective
    simp only [WithTop.coe_sum]
    simpa only [hL, hR] using hOrder
  rw [← hX, ← hY, ← hU, ← hV]
  simp only [localConstituentsAt_classData, countTwistedLocalConstituentPairs_of_families,
    countLocalConstituentPairs_of_families]
  rw [← Fintype.sum_prod_type']
  exact hInt

/-- Three pair counts force equality of the upper local multisets when the lower
multisets agree. -/
theorem localConstituentsAt_eq_of_pairEngine
    (A B : IsobaricData F) (C D : IsobaricData E)
    (hAu : A.IsUnitary) (hBu : B.IsUnitary) (hCu : C.IsUnitary) (hDu : D.IsUnitary)
    (hCA : C.IsWeakBaseChangeOf.{uF, uE, uP, uQ} A) (hDB : D.IsWeakBaseChangeOf.{uF, uE, uP, uQ} B)
    (v : FinitePlace F) (w : FinitePlacesAbove E v) (hw : ∀ w', w' = w)
    (hAs : ∀ c ∈ A, c.2.HasSupercuspidalComponent.{uF, uA} v)
    (hBs : ∀ c ∈ B, c.2.HasSupercuspidalComponent.{uF, uB} v)
    (hCs : ∀ c ∈ C, c.2.HasSupercuspidalComponent.{uE, uC} w.1)
    (hDs : ∀ c ∈ D, c.2.HasSupercuspidalComponent.{uE, uD} w.1)
    (hLocal : A.localConstituentsAt v = B.localConstituentsAt v) :
    C.localConstituentsAt w.1 = D.localConstituentsAt w.1 := by
  obtain ⟨κ, hκ⟩ := (HeckeCharacter.cyclicNormKernelCharacter F E).1
  have hAA := countLocalConstituentPairs_weakBaseChange hEuler hF hE
    A A C C hAu hAu hCu hCu hCA hCA v w hw hAs hAs hCs hCs κ hκ
  have hAB := countLocalConstituentPairs_weakBaseChange hEuler hF hE
    A B C D hAu hBu hCu hDu hCA hDB v w hw hAs hBs hCs hDs κ hκ
  have hBB := countLocalConstituentPairs_weakBaseChange hEuler hF hE
    B B D D hBu hBu hDu hDu hDB hDB v w hw hBs hBs hDs hDs κ hκ
  apply eq_of_countLocalConstituentPairs
  · rw [← hAA, ← hAB, hLocal]
  · rw [← hBB, ← hAB, hLocal]

end Transfer

/-- The completed pair equations imply the restricted one-step comparison over arbitrary
number fields, given cofinite Euler matching for the two weak transfers. -/
theorem isobaricWeakBaseChangeLocalConstituents_of_pairMatching
    (hEuler : IsobaricWeakBaseChangePairMatchingStatement.{uF, uE, uP, uQ, uP, uQ, 0, 0, 0, 0}) :
    IsobaricWeakBaseChangeLocalConstituentsStatement.{uF, uE, uP, uQ} := by
  intro F E _ _ _ _ _ _ _ _ _ A B C D hA hB hC hD hCA hDB v w hw hAs hBs hCs hDs hLocal
  refine localConstituentsAt_eq_of_pairEngine hEuler (fun S => ?_) (fun S => ?_)
    A B C D hA hB hC hD hCA hDB v w hw hAs hBs hCs hDs hLocal
  · exact S.hasEngineInputs_of_globalEquation cuspidalPairGlobalFunctionalEquation
      (CuspidalWhittaker.exists_adelicCharacter_ne_one F)
      (standardGlobalAdditiveCharacter_diagonal F)
  · exact S.hasEngineInputs_of_globalEquation cuspidalPairGlobalFunctionalEquation
      (CuspidalWhittaker.exists_adelicCharacter_ne_one E)
      (standardGlobalAdditiveCharacter_diagonal E)

end Langlands.Automorphic.Unramified
