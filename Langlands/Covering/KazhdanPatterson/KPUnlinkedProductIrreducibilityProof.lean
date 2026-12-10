import Langlands.Covering.KazhdanPatterson.KPSegmentHeadSingletonBase
import Langlands.Covering.KazhdanPatterson.KPSegmentSingletonBaseProof
import Langlands.Covering.KazhdanPatterson.KPTerminalSingletonHeadProduct
import Langlands.Covering.KazhdanPatterson.KPUnlinkedProductsFromSingletonBase

/-! # Irreducibility of products of weakly unlinked Kazhdan–Patterson segments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

universe u

attribute [local instance] trivialCoefficientAction

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "G" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "𝓡" s:max => KPFamilyRep K H c ε D s
set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

omit [NeZero n] in
private def HeadPairIrreducible (A B : Seg) : Prop :=
  ∀ {ωX : Subgroup.center (G A.val.degree).Extension →* ℂˣ}
    {ωY : Subgroup.center (G B.val.degree).Extension →* ℂˣ}
    {X : 𝓡 A.val.degree} {Y : 𝓡 B.val.degree},
    IsKPSegmentHead hn hA K H c D ε A.val ωX X →
    IsKPSegmentHead hn hA K H c D ε B.val ωY Y →
    ∀ {w : ℕ} (hw : A.val.degree + B.val.degree = w)
      {ωW : Subgroup.center (G w).Extension →* ℂˣ} {W : 𝓡 w},
    IsKPPairProduct (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
      A.val.degree_pos B.val.degree_pos hw X Y ωW W →
    letI := (D w).topology
    W.obj.IsIrreducible

omit [NeZero n] in
set_option maxHeartbeats 150000 in
set_option maxRecDepth 100 in
private theorem headPair_smallSingleton
    (hinit : HasKPInitialSingletonHeadProducts hn hA K H c D ε)
    (hterm : HasKPTerminalSingletonHeadProducts hn hA K H c D ε)
    (hmiddle : ∀ (Δ : Seg) (a : ℤ), HeadPairIrreducible
      (Δ.interval (a + 1) 1 Nat.one_pos) (Δ.interval a 3 (by decide)))
    (A : Seg) (i : Fin A.val.length)
    (hsmall : A.val.length = 2 ∨ (A.val.length = 3 ∧ i.val = 1)) :
    HeadPairIrreducible (A.singletonAt i) A := by
  obtain ⟨⟨r, hr, ρ, s, a, l, hl⟩, hAline⟩ := A
  change l = 2 ∨ (l = 3 ∧ i.val = 1) at hsmall
  rcases hsmall with h₂ | ⟨h₃, hi⟩
  · subst l
    let Δ : Seg := ⟨⟨r, hr, ρ, s, a, 2, hl⟩, hAline⟩
    let At (t : ℤ) := HeadPairIrreducible (Δ.interval t 1 Nat.one_pos)
      (Δ.interval a 2 (by decide))
    change At (a + (i.val : ℤ))
    have hi₂ : i.val < 2 := i.isLt
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi | hi
    · rw [show a + (i.val : ℤ) = a by omega]
      exact @hinit Δ a
    · rw [show a + (i.val : ℤ) = a + 1 by omega]
      exact @hterm Δ a
  · subst l
    let Δ : Seg := ⟨⟨r, hr, ρ, s, a, 3, hl⟩, hAline⟩
    let At (t : ℤ) := HeadPairIrreducible (Δ.interval t 1 Nat.one_pos)
      (Δ.interval a 3 (by decide))
    change At (a + (i.val : ℤ))
    rw [show a + (i.val : ℤ) = a + 1 by omega]
    exact @hmiddle Δ a

set_option maxHeartbeats 350000 in
private theorem headPair_commute_reversed
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPIrreducibleProductCommutationFor hn hA K H c D ε)
    {A B : Seg} (hirr : HeadPairIrreducible A B) :
    KPSegmentHeadsCommute hn hA K H c D ε B A := by
  intro ωB ωA LB LA hLB hLA N hBA ω Q hQ
  have hAB : A.val.degree + B.val.degree = N := (Nat.add_comm _ _).trans hBA
  have hAi := hLA.isIrreducible
  have hBi := hLB.isIrreducible
  obtain ⟨P, hP⟩ := hcalc.exists_pair_swap B.val.degree_pos A.val.degree_pos hBA hAB hBi hAi hQ
  have hPi := @hirr ωA ωB LA LB hLA hLB N hAB ω P hP
  obtain ⟨e⟩ := hcomm.pair A.val.degree_pos B.val.degree_pos hAB hBA hAi hBi hP hQ hPi
  exact IsKPCommutingProduct.of_iso hQ hP (kpGenuine_isIrreducible_of_iso e hPi) e.symm

omit [NeZero n] in
set_option maxHeartbeats 250000 in
private theorem hasIrreducibleUnlinkedHeadPairs_of_commute
    (hcomm : ∀ A B : Seg, ¬ A.IsWeaklyLinked B → KPSegmentHeadsCommute hn hA K H c D ε A B) :
    KPSegmentRepresentationChoice.HasIrreducibleUnlinkedPairs
      (KPCuspidalSegment.IsHeadRepresentation
        (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)) := by
  intro A B hUn X Y hX hY w hw ω m τ hτ
  obtain ⟨ωX, hLX⟩ := hX
  obtain ⟨ωY, hLY⟩ := hY
  let shape := BlockShape.ofPair A.val.degree B.val.degree A.val.degree_pos B.val.degree_pos hw
  let W : 𝓡 w := (kpNormalizedInduction (G w) (D w) hn ε shape).obj τ
  have hW : IsKPPairProduct (hn := hn) (hA := hA) (K := K) (H := H) (c := c)
      (D := D) (ε := ε) A.val.degree_pos B.val.degree_pos hw X Y ω W :=
    IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct hτ
  exact (hcomm A B hUn ωX ωY X Y hLX hLY hw ω W hW).1

end General

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c))))

local notation "K₀" => fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
set_option hygiene false in
local notation "Seg₀" η:max => KPCuspidalSegment.{u, u} hn hA K₀ H c D η

include hH hψ in
set_option maxHeartbeats 400000 in
set_option maxRecDepth 160 in
/-- The two endpoint cases in length two and the middle case in length three
give the singleton base for segment cosocle commutation. -/
theorem kpHeadSingletonBase : KPHeadSingletonBaseFor H hn hA c hc ψ D := by
  intro ε A i hsmall
  let calcFor (η : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
      KPProductCalculus hn hA K₀ H c D η :=
    kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c hc ψ hψ D η
  let criterion (η : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
      KPJacquetInductionSupportCriterionFor hn hA K₀ H c D η :=
    kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion
      F n hζ hn hA H hH c hc ψ hψ D η
  let factors (η : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
      KPTensorFactorsFor hn hA K₀ H c D η :=
    fun {r} => kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D η (r := r)
  have hinit (η : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
      HasKPInitialSingletonHeadProducts hn hA K₀ H c D η :=
    isIrreducible_initialSingletonHeadPair hζ hH hψ (calcFor η) (criterion η) (factors η)
  have hterm : HasKPTerminalSingletonHeadProducts hn hA K₀ H c D ε :=
    hasKPTerminalSingletonHeadProducts_of_initial hζ hH hψ (hinit ε.inverse)
  have hmiddle (Δ : Seg₀ ε) (a : ℤ) : HeadPairIrreducible
      (Δ.interval (a + 1) 1 Nat.one_pos) (Δ.interval a 3 (by decide)) := by
    intro ωX ωY X Y hX hY w hw ωW W hW
    have hm : (Δ.interval (a + 1) 1 Nat.one_pos).val.twiceMidpoint =
        (Δ.interval a 3 (by decide)).val.twiceMidpoint := by
      change 2 * (a + 1) + 1 - 1 = 2 * a + 3 - 1
      omega
    exact isIrreducible_centeredSegmentHeadPair hζ hH hψ (criterion ε) (factors ε) Δ
      Nat.one_pos (by decide : 0 < 3) hm (by omega) hX hY hw hW
  have hirr : HeadPairIrreducible (A.singletonAt i) A := by
    intro ωX ωY X Y hX hY w hw ωW W hW
    exact headPair_smallSingleton (hinit ε) hterm hmiddle A i hsmall hX hY hw hW
  exact headPair_commute_reversed (calcFor ε)
    (kpIrreducibleProductCommutationFor hζ H hH hn hA c hc ψ hψ D ε) (@hirr)

end Family

set_option maxHeartbeats 300000 in
private theorem unlinkedHeadPairIrreducibility : KPUnlinkedHeadPairIrreducibilityStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ
  dsimp only
  intro D ε
  have hbase := kpHeadSingletonBase hζ H hH hn hA c hc ψ hψ D
  have hnear := kpNearNestedHeadCommuteFor_of_singletonBase hζ H hH hn hA c hc ψ hψ D hbase
  exact hasIrreducibleUnlinkedHeadPairs_of_commute
    (kpSegmentHeadsCommute_of_not_isWeaklyLinked_of_near hζ H hH hn hA c hc ψ hψ D hnear ε)

/-- In the parameter-`c` Kazhdan–Patterson family, a realized product of the
socle or cosocle representations of pairwise weakly unlinked segments is irreducible. -/
theorem kpUnlinkedProductIrreducibility : KPUnlinkedProductIrreducibilityStatement.{u} :=
  kpUnlinkedProductIrreducibility_of_singletonBase_and_headPairs
    kpSegmentSingletonBase unlinkedHeadPairIrreducibility

end Langlands.KazhdanPatterson
