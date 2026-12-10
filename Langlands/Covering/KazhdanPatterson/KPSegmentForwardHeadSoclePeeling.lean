import Langlands.Covering.KazhdanPatterson.KPSegmentHeadPeeling
import Langlands.Covering.KazhdanPatterson.KPSegmentPeelingIntervals
import Langlands.Covering.KazhdanPatterson.KPSegmentReverseSocleEarlierPeel

/-! # Terminal peeling for the socle of a forward cosocle product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Langlands.Classification (IsIrreducibleSocle)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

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
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Char" s:max => Subgroup.center (𝒢 s).Extension →* ℂˣ

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K₀ H c D ε

set_option hygiene false in
local notation "Pair" => IsKPPairProduct (hn := hn) (hA := hA)
  (K := K₀) (H := H) (c := c) (D := D) (ε := ε)

set_option hygiene false in
local notation "SubPair" => IsSubrepresentationOfKPPairProduct (hn := hn) (hA := hA)
  (K := K₀) (H := H) (c := c) (D := D) (ε := ε)

set_option hygiene false in
local notation "Head" => IsKPSegmentHead hn hA K₀ H c D ε

set_option hygiene false in
local notation "Split" => IsKPSubrepresentationAndReverseQuotient
  (K := K₀) (H := H) (c := c) (D := D) (ε := ε) hn hA

set_option maxHeartbeats 600000 in
private theorem intervalHead_splitLast
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hrev : KPSegmentHeadReversedSocleFor hn hA K₀ H c D ε)
    (E : Seg) (x : ℤ) {a : ℕ} (ha : 0 < a) (hq : 0 < a - 1) :
    let A := E.interval x a ha
    let I := E.interval x (a - 1) hq
    let T := E.interval (x + ((a - 1 : ℕ) : ℤ)) 1 Nat.one_pos
    ∀ (hTI : T.val.degree + I.val.degree = A.val.degree)
      {ωA : Char A.val.degree} {ωI : Char I.val.degree} {ωT : Char T.val.degree}
      {LA : 𝓡 A.val.degree} {LI : 𝓡 I.val.degree} {LT : 𝓡 T.val.degree},
      Head A.val ωA LA → Head I.val ωI LI → Head T.val ωT LT →
      Split T.val.degree_pos I.val.degree_pos hTI LT LI LA ωA := by
  intro A I T hTI ωA ωI ωT LA LI LT hLA hLI hLT
  have hqm : a - 1 < A.val.length := by
    change a - 1 < a
    omega
  have hT : A.terminal (a - 1) hqm = T := by
    apply Subtype.ext
    simp only [A, T, KPCuspidalSegment.terminal, KPCuspidalSegment.interval, KPSegment.terminal]
    congr 1
    omega
  have hs : ∀ (U : Seg), A.terminal (a - 1) hqm = U →
      ∀ (hUI : U.val.degree + I.val.degree = A.val.degree)
        {ωU : Char U.val.degree} {LU : 𝓡 U.val.degree}, Head U.val ωU LU →
        Split U.val.degree_pos I.val.degree_pos hUI LU LI LA ωA := by
    intro U hU hUI ωU LU hLU
    subst U
    exact hcalc.segmentHead_split_subrepresentation_and_reverseQuotient A.val
      A.property.1.1 A.property.1.2 (a - 1) hq hqm hLA hLI hLU
      (hrev A ωA LA hLA) (hrev I ωI LI hLI) (hrev _ ωU LU hLU)
  exact hs T hT hTI hLT

include hH hψ in
set_option maxHeartbeats 900000 in
private theorem intervalHeads_tripleMultiplicityOne
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    (E : Seg) (x y z : ℤ) {b d N : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hxy : ∀ i : Fin b, x ≠ y + (i.val : ℤ))
    (hzy : ∀ i : Fin b, z + ((d - 1 : ℕ) : ℤ) ≠ y + (i.val : ℤ))
    (hxz : x ≠ z + ((d - 1 : ℕ) : ℤ)) :
    let X := E.interval x 1 Nat.one_pos
    let Y := E.interval y b hb
    let Z := E.interval z d hd
    ∀ (h : X.val.degree + Y.val.degree + Z.val.degree = N)
      {ωX : Char X.val.degree} {ωY : Char Y.val.degree} {ωZ : Char Z.val.degree}
      {LX : 𝓡 X.val.degree} {LY : 𝓡 Y.val.degree} {LZ : 𝓡 Z.val.degree},
      Head X.val ωX LX → Head Y.val ωY LY → Head Z.val ωZ LZ →
      ∀ ω : Char N, IsKPProductJacquetMultiplicityOne hn hA K₀ H c D ε
        (BlockShape.ofTriple _ _ _ X.val.degree_pos Y.val.degree_pos Z.val.degree_pos h)
        (Nat.succ_pos 2)
        (blockTripleFamily (T := fun r => 𝓡 r) X.val.degree_pos Y.val.degree_pos Z.val.degree_pos h LX LY LZ) ω := by
  intro X Y Z h ωX ωY ωZ LX LY LZ hLX hLY hLZ ω
  refine hcrit.tripleMultiplicityOne X.val.degree_pos Y.val.degree_pos Z.val.degree_pos h
    hLX.isIrreducible hLY.isIrreducible hLZ.isIrreducible (u := X.memberWeakClass 0)
    (v := Z.lastMemberWeakClass) (S := Y.weakSupportMultiset) ?_ ?_ ?_ ?_
    (fun T hT => hLY.isKPWeakCuspidalSupport_eq hζ H hH hn hA c hc ψ hψ D ε hfac Y hT)
    (hLZ.kpJacquetHeadContains_lastMemberWeakClass hζ H hH hn hA c hc ψ hψ D ε hfac Z) ω
  · exact KPCuspidalSegment.memberWeakClass_ne_of_start_add_ne
      (Δ := X) (Δ' := Z) (i := 0) (j := d - 1) rfl rfl rfl
      (by change x + 0 ≠ z + ((d - 1 : ℕ) : ℤ); simpa only [add_zero] using hxz)
  · intro hm
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hm
    exact KPCuspidalSegment.memberWeakClass_ne_of_start_add_ne
      (Δ := X) (Δ' := Y) (i := 0) (j := i.val) rfl rfl rfl
      (by change x + 0 ≠ y + (i.val : ℤ); simpa only [add_zero] using hxy i) hi.symm
  · intro hm
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hm
    exact KPCuspidalSegment.memberWeakClass_ne_of_start_add_ne
      (Δ := Z) (Δ' := Y) (i := d - 1) (j := i.val) rfl rfl rfl
      (by change z + ((d - 1 : ℕ) : ℤ) ≠ y + (i.val : ℤ); exact hzy i) hi.symm
  · intro T hT
    have hs := hLX.isKPWeakCuspidalSupport_eq hζ H hH hn hA c hc ψ hψ D ε hfac X hT
    change T = Multiset.map (fun i : Fin 1 => X.memberWeakClass i) Finset.univ.val at hs
    rw [show (Finset.univ : Finset (Fin 1)) = {0} by decide] at hs
    simpa only [Finset.singleton_val, Multiset.map_singleton, Fin.val_zero] using hs

include hH hψ in
set_option maxHeartbeats 1300000 in
/-- The socle of the product of two preceding cosocles embeds into the product of the
last member of the first segment and any irreducible subrepresentation of the shortened product,
at its original outer character. -/
theorem KPProductCalculus.forwardHeadSocle_subrepresentation_of_peel_first
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    (hrev : KPSegmentHeadReversedSocleFor hn hA K₀ H c D ε)
    (E : Seg) {x y : ℤ} {a b N t : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < a - 1)
    (hend : x + (a : ℤ) < y + (b : ℤ)) :
    let A := E.interval x a ha
    let B := E.interval y b hb
    let I := E.interval x (a - 1) hq
    let T := E.interval (x + ((a - 1 : ℕ) : ℤ)) 1 Nat.one_pos
    ∀ (h : A.val.degree + B.val.degree = N) (hshort : I.val.degree + B.val.degree = t)
      (hpeel : T.val.degree + t = N)
      {ωA : Char A.val.degree} {ωB : Char B.val.degree} {ωI : Char I.val.degree} {ωT : Char T.val.degree}
      {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree} {LI : 𝓡 I.val.degree} {LT : 𝓡 T.val.degree},
      Head A.val ωA LA → Head B.val ωB LB → Head I.val ωI LI → Head T.val ωT LT →
      ∀ {ωU : Char t} {U : 𝓡 t}, (letI := (D t).topology; U.obj.IsIrreducible) →
        SubPair I.val.degree_pos B.val.degree_pos hshort LI LB ωU U →
        ∀ {ω : Char N} {P S : 𝓡 N}, Pair A.val.degree_pos B.val.degree_pos h LA LB ω P →
          (letI := (D N).topology; IsIrreducibleSocle P.obj.representation S.obj.representation) →
          SubPair T.val.degree_pos (hshort ▸ Nat.add_pos_left I.val.degree_pos _) hpeel LT U ω S := by
  intro A B I T h hshort hpeel ωA ωB ωI ωT LA LB LI LT hLA hLB hLI hLT ωU U hUi hU ω P S hP hS
  have hTI : T.val.degree + I.val.degree = A.val.degree := by omega
  obtain ⟨R, _, hR, _, hAR, _⟩ := intervalHead_splitLast H hn hA c hc ψ D ε hcalc hrev
    E x ha hq hTI hLA hLI hLT
  obtain ⟨Q, hQ, hUQ⟩ := hU
  have hmult := intervalHeads_tripleMultiplicityOne hζ H hH hn hA c hc ψ hψ D ε hcrit hfac E
    (x + ((a - 1 : ℕ) : ℤ)) x y hq hb
    (fun i => by have hi := i.isLt; omega) (fun i => by have hi := i.isLt; omega)
    (by omega) (by omega : T.val.degree + I.val.degree + B.val.degree = N) hLT hLI hLB ω
  exact hcalc.socle_isSubrepresentationOf_pair_of_leftSplit T.val.degree_pos I.val.degree_pos
    B.val.degree_pos hTI hshort h hpeel hLT.isIrreducible hLI.isIrreducible hLB.isIrreducible
    hLA.isIrreducible hUi hR hAR hQ hUQ hP hS hmult

include hH hψ in
set_option maxHeartbeats 1300000 in
/-- If the last member of the second segment is separated from the first segment, the socle
embeds into the product of that last member and any irreducible subrepresentation of the shortened
product, at its original outer character. -/
theorem KPProductCalculus.forwardHeadSocle_subrepresentation_of_peel_second
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    (hrev : KPSegmentHeadReversedSocleFor hn hA K₀ H c D ε)
    (E : Seg) {x y : ℤ} {a b N t : ℕ} (ha : 0 < a) (hb : 0 < b) (hq : 0 < b - 1)
    (hgap : x + (a : ℤ) + 1 < y + (b : ℤ)) :
    let A := E.interval x a ha
    let B := E.interval y b hb
    let I := E.interval y (b - 1) hq
    let T := E.interval (y + ((b - 1 : ℕ) : ℤ)) 1 Nat.one_pos
    KPSegmentHeadsCommute hn hA K₀ H c D ε T A →
    ∀ (h : A.val.degree + B.val.degree = N) (hshort : A.val.degree + I.val.degree = t)
      (hpeel : T.val.degree + t = N)
      {ωA : Char A.val.degree} {ωB : Char B.val.degree} {ωI : Char I.val.degree} {ωT : Char T.val.degree}
      {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree} {LI : 𝓡 I.val.degree} {LT : 𝓡 T.val.degree},
      Head A.val ωA LA → Head B.val ωB LB → Head I.val ωI LI → Head T.val ωT LT →
      ∀ {ωU : Char t} {U : 𝓡 t}, (letI := (D t).topology; U.obj.IsIrreducible) →
        SubPair A.val.degree_pos I.val.degree_pos hshort LA LI ωU U →
        ∀ {ω : Char N} {P S : 𝓡 N}, Pair A.val.degree_pos B.val.degree_pos h LA LB ω P →
          (letI := (D N).topology; IsIrreducibleSocle P.obj.representation S.obj.representation) →
          SubPair T.val.degree_pos (hshort ▸ Nat.add_pos_left A.val.degree_pos _) hpeel LT U ω S := by
  intro A B I T hcomm h hshort hpeel ωA ωB ωI ωT LA LB LI LT hLA hLB hLI hLT ωU U hUi hU ω P S hP hS
  have hTI : T.val.degree + I.val.degree = B.val.degree := by omega
  obtain ⟨R, _, hR, _, hBR, _⟩ := intervalHead_splitLast H hn hA c hc ψ D ε hcalc hrev
    E y hb hq hTI hLB hLI hLT
  obtain ⟨Q, hQ, hUQ⟩ := hU
  obtain ⟨ωC, C, hC⟩ := hcalc.exists_character_pair T.val.degree_pos A.val.degree_pos rfl
    hLT.isIrreducible hLA.isIrreducible
  have hC' := hcomm ωT ωA LT LA hLT hLA rfl ωC C hC
  have hmult := intervalHeads_tripleMultiplicityOne hζ H hH hn hA c hc ψ hψ D ε hcrit hfac E
    (y + ((b - 1 : ℕ) : ℤ)) x y ha hq
    (fun i => by have hi := i.isLt; omega) (fun i => by have hi := i.isLt; omega)
    (by omega) (by omega : T.val.degree + A.val.degree + I.val.degree = N) hLT hLA hLI ω
  exact hcalc.socle_isSubrepresentationOf_pair_of_commuting_rightSplit T.val.degree_pos A.val.degree_pos
    I.val.degree_pos rfl hTI hshort h hpeel hLT.isIrreducible hLA.isIrreducible hLI.isIrreducible
    hLB.isIrreducible hUi hC' hR hBR hQ hUQ hP hS hmult

end Langlands.KazhdanPatterson
