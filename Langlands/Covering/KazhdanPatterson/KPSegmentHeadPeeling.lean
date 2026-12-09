import Langlands.Covering.KazhdanPatterson.KPSegmentHeadCommutation
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitReverseQuotient
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductWeakSupport

/-! # Removing an initial singleton from a product of segment cosocles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Generic

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Char" s:max => Subgroup.center (𝒢 s).Extension →* ℂˣ

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

omit [NeZero n] in
/-- A segment cosocle is irreducible. -/
theorem IsKPSegmentHead.isIrreducible
    {Δ : KPSegment.{u, u, u} (fun r => 𝒢 r) D ε} {ω : Char Δ.degree} {L : 𝓡 Δ.degree}
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L) :
    letI := (D Δ.degree).topology; L.obj.IsIrreducible :=
  hL.choose_spec.choose_spec.2.1

omit [NeZero n] in
/-- The two inducing words of a one-member segment agree. -/
theorem IsKPSegmentReversedSocle.isKPSegmentSocle_of_length_eq_one
    {Δ : KPSegment.{u, u, u} (fun r => 𝒢 r) D ε} (hlen : Δ.length = 1)
    {ω : Char Δ.degree} {L : 𝓡 Δ.degree}
    (hL : IsKPSegmentReversedSocle hn hA K H c D ε Δ ω L) :
    IsKPSegmentSocle hn hA K H c D ε Δ ω L := by
  have hword : Δ.factorsDown = Δ.factors := by
    funext i
    have hi : (i : ℕ) < Δ.length := i.isLt
    have hi₀ : (i : ℕ) = 0 := Nat.lt_one_iff.mp (hlen ▸ hi)
    have he : Δ.length - 1 - i.val = i.val := by omega
    exact (Δ.factorsDown_apply i).trans ((congrArg Δ.member he).trans (Δ.factors_apply i).symm)
  let m := hL.choose
  let τ := hL.choose_spec.choose
  let IsTensor (π : ∀ i : Fin Δ.shape.length, 𝓡 (Δ.shape.size i)) :=
    IsGenuineMetaplecticTensorProduct Δ.shape n (𝒢 Δ.degree) hn (D Δ.degree) ε
      (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos π ω τ
  have hτ : IsTensor Δ.factorsDown := hL.choose_spec.choose_spec.1
  have ht : IsTensor Δ.factors := (congrArg IsTensor hword).mp hτ
  exact ⟨m, τ, ht, hL.choose_spec.choose_spec.2⟩

set_option maxHeartbeats 600000 in
/-- Head commutation is symmetric, by existence of the swapped product and
uniqueness of the realization of a specified order at its character. -/
theorem KPSegmentHeadsCommute.symm (hcalc : KPProductCalculus hn hA K H c D ε)
    {A B : Seg} (hcomm : KPSegmentHeadsCommute hn hA K H c D ε A B) :
    KPSegmentHeadsCommute hn hA K H c D ε B A := by
  intro ωB ωA LB LA hLB hLA N hBA ω Q hQ
  have hAB : A.val.degree + B.val.degree = N := (Nat.add_comm _ _).trans hBA
  have hAi := hLA.isIrreducible
  have hBi := hLB.isIrreducible
  obtain ⟨P, hP⟩ := hcalc.exists_pair_swap B.val.degree_pos A.val.degree_pos hBA hAB hBi hAi hQ
  have hPQ : IsKPCommutingProduct hn hA K H c D ε A.val.degree_pos B.val.degree_pos
      hAB hBA LA LB ω P :=
    hcomm ωA ωB LA LB hLA hLB hAB ω P hP
  have hBiAi := blockPairFamily_isIrreducible B.val.degree_pos A.val.degree_pos hBA LB LA hBi hAi
  have hN := hBA ▸ Nat.add_pos_left B.val.degree_pos A.val.degree
  obtain ⟨e⟩ := IsKPInducedProduct.nonempty_iso hBiAi hN hcalc.skew hcalc.radical hcalc.torus
    hPQ.2.2 hQ
  exact IsKPCommutingProduct.of_iso hQ hP (kpGenuine_isIrreducible_of_iso e hPQ.1) e.symm

end Generic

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
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option hygiene false in
local notation "K₀" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0

set_option hygiene false in
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K₀ s) (determinantTwist H c)

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K₀ H c D ε

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Char" s:max => Subgroup.center (𝒢 s).Extension →* ℂˣ

set_option hygiene false in
local notation "Pair" => IsKPPairProduct (hn := hn) (hA := hA)
  (K := K₀) (H := H) (c := c) (D := D) (ε := ε)

include hH hψ in
set_option maxHeartbeats 800000 in
/-- Every weak support of an irreducible product of two segment cosocles uses
only weak classes of members of the two segments. -/
theorem KPProductCalculus.headPair_supportInMembers
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    {A B : Seg} {ωA : Char A.val.degree} {ωB : Char B.val.degree}
    {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree}
    (hLA : IsKPSegmentHead hn hA K₀ H c D ε A.val ωA LA)
    (hLB : IsKPSegmentHead hn hA K₀ H c D ε B.val ωB LB)
    {ω : Char (A.val.degree + B.val.degree)} {P : 𝓡 (A.val.degree + B.val.degree)}
    (hP : Pair A.val.degree_pos B.val.degree_pos rfl LA LB ω P)
    (hPi : letI := (D (A.val.degree + B.val.degree)).topology; P.obj.IsIrreducible) :
    KPWeakSupportInSegmentMembers A B P := by
  intro T hT v hvT
  let shape := BlockShape.ofPair _ _ A.val.degree_pos B.val.degree_pos rfl
  let π := blockPairFamily (T := fun r => 𝓡 r) A.val.degree_pos B.val.degree_pos rfl LA LB
  let support : Fin shape.length → Multiset (KPWeakClass hn K₀ H c D ε) :=
    Fin.cons A.weakSupportMultiset (Fin.cons B.weakSupportMultiset finZeroElim)
  have hπ := blockPairFamily_isIrreducible (K := K₀) (H := H) (c := c) (D := D) (ε := ε)
    A.val.degree_pos B.val.degree_pos rfl LA LB hLA.isIrreducible hLB.isIrreducible
  have hSupport : ∀ i, IsKPWeakCuspidalSupport hn hA K₀ H c D ε (π i) (support i) := by
    intro i
    fin_cases i
    · exact hLA.has_weakCuspidalSupport hζ H hH hn hA c hc ψ hψ D ε hfac A
    · exact hLB.has_weakCuspidalSupport hζ H hH hn hA c hc ψ hψ D ε hfac B
  have hSum := hP.weakCuspidalSupport_eq_sum_of_subrepresentation hcalc
    (Nat.add_pos_left A.val.degree_pos _) hπ hSupport hPi (SmoothRep.isSubrepresentation_self _) hT
  have hv : v ∈ A.weakSupportMultiset + B.weakSupportMultiset :=
    (hSum.trans (Fin.sum_univ_two support)) ▸ hvT
  rcases Multiset.mem_add.mp hv with hA' | hB'
  · obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hA'
    exact Or.inl ⟨i, hi⟩
  · obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hB'
    exact Or.inr ⟨i, hi⟩

omit [NeZero n] in
/-- Initial singleton removal for segment cosocles. If the second segment
avoids the first weak class and commutes with both pieces of the first
segment, the two full cosocles commute. -/
def KPHeadPeelingFor : Prop :=
  ∀ (A B : Seg) (hlen : 1 < A.val.length),
    (∀ i : Fin B.val.shape.length, B.memberWeakClass i ≠ A.memberWeakClass 0) →
    KPSegmentHeadsCommute hn hA K₀ H c D ε (A.initial 1 Nat.one_pos) B →
    KPSegmentHeadsCommute hn hA K₀ H c D ε (A.terminal 1 hlen) B →
    KPSegmentHeadsCommute hn hA K₀ H c D ε A B

include hH hψ in
set_option maxHeartbeats 1500000 in
/-- The initial singleton split and the exchange criterion give cosocle
commutation when the initial class is absent from the other segment. -/
theorem kpHeadPeelingFor (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε) : KPHeadPeelingFor H hn hA c hc ψ D ε := by
  intro A B hlen havoid hIcomm hTcomm ωA ωB LA LB hLA hLB N hAB ω P hP
  let I := A.initial 1 Nat.one_pos
  let T := A.terminal 1 hlen
  have hIA := I.val.degree_pos
  have hTA := T.val.degree_pos
  have hB := B.val.degree_pos
  have hIT : I.val.degree + T.val.degree = A.val.degree :=
    A.val.initial_degree_add_terminal_degree 1 Nat.one_pos hlen
  have hTI : T.val.degree + I.val.degree = A.val.degree := (Nat.add_comm _ _).trans hIT
  have hBA : B.val.degree + A.val.degree = N := (Nat.add_comm _ _).trans hAB
  obtain ⟨ωI, _, LI, _, hLI⟩ := KPCuspidalSegment.exists_socle_head_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead I
  obtain ⟨ωT, _, LT, _, hLT⟩ := KPCuspidalSegment.exists_socle_head_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead T
  have hrev : KPSegmentHeadReversedSocleFor hn hA K₀ H c D ε :=
    kpSegmentHeadReversedSocleFor hζ H hH hn hA c hc ψ hψ D ε
  have hLIr := hrev I ωI LI hLI
  have hSplit := hcalc.segmentHead_split_subrepresentation_and_reverseQuotient A.val
    A.property.1.1 A.property.1.2 1 Nat.one_pos hlen hLA hLI hLT
    (hrev A ωA LA hLA) hLIr (hrev T ωT LT hLT)
  obtain ⟨J, J', hJ, hJ', hSub, hQuot⟩ := hSplit
  have hIi := hLI.isIrreducible
  have hTi := hLT.isIrreducible
  have hAi := hLA.isIrreducible
  have hBi := hLB.isIrreducible
  obtain ⟨ωW, W, hW⟩ := hcalc.exists_character_pair (x := LI) (y := LB) hIA hB rfl hIi hBi
  obtain ⟨ωX, X, hX⟩ := hcalc.exists_character_pair (x := LT) (y := LB) hTA hB rfl hTi hBi
  have hWC : IsKPCommutingProduct hn hA K₀ H c D ε hIA hB rfl (Nat.add_comm _ _) LI LB ωW W :=
    hIcomm ωI ωB LI LB hLI hLB rfl ωW W hW
  have hXC : IsKPCommutingProduct hn hA K₀ H c D ε hTA hB rfl (Nat.add_comm _ _) LT LB ωX X :=
    hTcomm ωT ωB LT LB hLT hLB rfl ωX X hX
  have hSupp := KPProductCalculus.headPair_supportInMembers hζ H hH hn hA c hc ψ hψ D ε hcalc hfac
    hLT hLB hX hXC.1
  have hXavoid := hSupp.kpAvoidsWeakClass_terminal hlen Nat.one_pos havoid
  have hLIs := hLIr.isKPSegmentSocle_of_length_eq_one rfl
  have hRight : T.val.degree + B.val.degree + I.val.degree = N := by omega
  have hMult := hcrit.isKPProductJacquetMultiplicityOne_of_concentrated_right hIA
    (Nat.add_pos_left hTA _) hRight hIi (hLIs.initial_one_concentrated hfac A) hXC.1 hXavoid ω
  obtain ⟨Q, hQ⟩ := hcalc.exists_pair_swap A.val.degree_pos hB hAB hBA hAi hBi hP
  obtain ⟨hirr, _, ⟨e⟩⟩ := hcalc.exchangeMirror hIA hTA hB hIT hTI rfl (Nat.add_comm _ _)
    rfl (Nat.add_comm _ _) hAB hBA hIi hTi hBi hAi hWC.1 hXC.1 hJ hJ' hSub hQuot
    hWC.2.1 hWC.2.2 hXC.2.1 hXC.2.2 hP hQ hMult
  exact IsKPCommutingProduct.of_iso hP hQ hirr e

omit [NeZero n] in
/-- Terminal singleton removal for cosocles. If the second segment avoids the
last weak class and commutes with both pieces, the two full cosocles commute. -/
def KPHeadTerminalPeelingFor : Prop :=
  ∀ (A B : Seg) (q : ℕ) (hq : 0 < q) (hqm : q < A.val.length),
    A.val.length = q + 1 →
    (∀ i : Fin B.val.shape.length, B.memberWeakClass i ≠ (A.terminal q hqm).memberWeakClass 0) →
    KPSegmentHeadsCommute hn hA K₀ H c D ε (A.initial q hq) B →
    KPSegmentHeadsCommute hn hA K₀ H c D ε (A.terminal q hqm) B →
    KPSegmentHeadsCommute hn hA K₀ H c D ε A B

include hH hψ in
set_option maxHeartbeats 1500000 in
/-- On removing the terminal singleton, the multiplicity-one test is taken
with that singleton first. -/
theorem kpHeadTerminalPeelingFor (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε) : KPHeadTerminalPeelingFor H hn hA c hc ψ D ε := by
  intro A B q hq hqm hlast havoid hIcomm hTcomm ωA ωB LA LB hLA hLB N hAB ω P hP
  let I := A.initial q hq
  let T := A.terminal q hqm
  have hIA := I.val.degree_pos
  have hTA := T.val.degree_pos
  have hB := B.val.degree_pos
  have hIT : I.val.degree + T.val.degree = A.val.degree :=
    A.val.initial_degree_add_terminal_degree q hq hqm
  have hTI : T.val.degree + I.val.degree = A.val.degree := (Nat.add_comm _ _).trans hIT
  have hBA : B.val.degree + A.val.degree = N := (Nat.add_comm _ _).trans hAB
  obtain ⟨ωI, _, LI, _, hLI⟩ := KPCuspidalSegment.exists_socle_head_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead I
  obtain ⟨ωT, _, LT, _, hLT⟩ := KPCuspidalSegment.exists_socle_head_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead T
  have hrev : KPSegmentHeadReversedSocleFor hn hA K₀ H c D ε :=
    kpSegmentHeadReversedSocleFor hζ H hH hn hA c hc ψ hψ D ε
  have hLTr := hrev T ωT LT hLT
  have hSplit := hcalc.segmentHead_split_subrepresentation_and_reverseQuotient A.val
    A.property.1.1 A.property.1.2 q hq hqm hLA hLI hLT
    (hrev A ωA LA hLA) (hrev I ωI LI hLI) hLTr
  obtain ⟨J, J', hJ, hJ', hSub, hQuot⟩ := hSplit
  have hIi := hLI.isIrreducible
  have hTi := hLT.isIrreducible
  have hAi := hLA.isIrreducible
  have hBi := hLB.isIrreducible
  obtain ⟨ωW, W, hW⟩ := hcalc.exists_character_pair (x := LT) (y := LB) hTA hB rfl hTi hBi
  obtain ⟨ωX, X, hX⟩ := hcalc.exists_character_pair (x := LI) (y := LB) hIA hB rfl hIi hBi
  have hWC : IsKPCommutingProduct hn hA K₀ H c D ε hTA hB rfl (Nat.add_comm _ _) LT LB ωW W :=
    hTcomm ωT ωB LT LB hLT hLB rfl ωW W hW
  have hXC : IsKPCommutingProduct hn hA K₀ H c D ε hIA hB rfl (Nat.add_comm _ _) LI LB ωX X :=
    hIcomm ωI ωB LI LB hLI hLB rfl ωX X hX
  have hSupp := KPProductCalculus.headPair_supportInMembers hζ H hH hn hA c hc ψ hψ D ε hcalc hfac
    hLI hLB hX hXC.1
  have hXavoid := hSupp.kpAvoidsWeakClass_initial hq hqm havoid
  have hLenT : T.val.length = 1 := by
    change A.val.length - q = 1
    omega
  have hLTs := hLTr.isKPSegmentSocle_of_length_eq_one hLenT
  have hLeft : T.val.degree + (I.val.degree + B.val.degree) = N := by omega
  have hMult := hcrit.isKPProductJacquetMultiplicityOne_of_concentrated hTA
    (Nat.add_pos_left hIA _) hLeft hTi (hLTs.terminal_last_concentrated hfac A hqm hlast)
    hXC.1 hXavoid ω
  obtain ⟨Q, hQ⟩ := hcalc.exists_pair_swap A.val.degree_pos hB hAB hBA hAi hBi hP
  obtain ⟨hirr, _, ⟨e⟩⟩ := hcalc.exchange hTA hIA hB hTI hIT rfl (Nat.add_comm _ _)
    rfl (Nat.add_comm _ _) hAB hBA hTi hIi hBi hAi hWC.1 hXC.1 hJ hJ' hSub hQuot
    hWC.2.1 hWC.2.2 hXC.2.1 hXC.2.2 hP hQ hMult
  exact IsKPCommutingProduct.of_iso hP hQ hirr e

end Family

end Langlands.KazhdanPatterson
