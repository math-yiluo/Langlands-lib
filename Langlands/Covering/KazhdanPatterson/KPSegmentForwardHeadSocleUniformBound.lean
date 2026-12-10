import Langlands.Covering.KazhdanPatterson.KPSegmentForwardHeadSoclePeeling
import Langlands.Covering.KazhdanPatterson.KPSegmentForwardHeadSocle
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadSeparatedCommutation
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadPairUniformJacquet
import Langlands.Covering.KazhdanPatterson.KPPairJacquetLengthBounds

/-! # The uniform Jacquet bound for the socle of a forward cosocle product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open Langlands.Classification (IsIrreducibleSocle)
open Classification.SegmentSocleJacquetReduction (blockShape_eq_of_size_eq)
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
local notation "FactorLength" => kpPairFactorJacquetLength (hn := hn)
  (K := K₀) (H := H) (c := c) (D := D) (ε := ε)

omit [NeZero n] in
/-- The uniform Jacquet lower bound for the socle of a product of two segment
cosocles in precedence order, at a fixed sum of the segment lengths. -/
def KPForwardSegmentSocleUniformBoundAt (m : ℕ) : Prop :=
  ∀ (E : Seg) {a b : ℕ} {x y : ℤ} (ha : 0 < a) (hb : 0 < b)
    (_ : x < y) (_ : x + (a : ℤ) < y + (b : ℤ)) (_ : y ≤ x + (a : ℤ)) (_ : a + b = m),
    let A := E.interval x a ha
    let B := E.interval y b hb
    ∀ {N : ℕ} (h : A.val.degree + B.val.degree = N)
      (C : BlockShape N) (_ : ∀ i, C.size i = E.val.rank)
      {ωA : Char A.val.degree} {ωB : Char B.val.degree}
      {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree},
      Head A.val ωA LA → Head B.val ωB LB →
      ∀ {ω : Char N} {P S : 𝓡 N}, Pair A.val.degree_pos B.val.degree_pos h LA LB ω P →
        (letI := (D N).topology; IsIrreducibleSocle P.obj.representation S.obj.representation) →
        (((a + b).choose b - (a + b).choose (x + (a : ℤ) - y).toNat : ℕ) : ℕ∞) ≤
          kpJacquetLength (𝒢 N) (D N) hn ε C S

private theorem second_peel_arithmetic {a b m : ℕ} {x y : ℤ}
    (htotal : a + b = m) (htouch : y ≤ x + (a : ℤ))
    (hgap : x + (a : ℤ) + 1 < y + (b : ℤ)) :
    0 < b - 1 ∧ a + (b - 1) = b + a - 1 ∧ a + (b - 1) = a + b - 1 ∧
      a + (b - 1) < m ∧ x + (a : ℤ) < y + ((b - 1 : ℕ) : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

include hH hψ in
set_option maxHeartbeats 250000 in
private theorem forwardSocle_secondContribution
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    (hSocle : KPForwardSegmentHeadSocleFor hn hA K₀ H c D ε)
    (hsep : KPSeparatedSegmentHeadsCommuteFor H hn hA c hc ψ D ε)
    (hrevSplit : KPSegmentHeadReversedSocleFor hn hA K₀ H c D ε)
    (hex : ∀ A : Seg, ∃ (ω : Char A.val.degree) (L : 𝓡 A.val.degree), Head A.val ω L)
    {m : ℕ} (ih : ∀ k < m, KPForwardSegmentSocleUniformBoundAt H hn hA c hc ψ D ε k)
    (E : Seg) {a b : ℕ} {x y : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hxy : x < y) (htouch : y ≤ x + (a : ℤ)) (htotal : a + b = m)
    (hgap : x + (a : ℤ) + 1 < y + (b : ℤ)) :
    let A := E.interval x a ha
    let B := E.interval y b hb
    let B₀ := E.interval (y + ((b - 1 : ℕ) : ℤ)) 1 Nat.one_pos
    let t := (b + a - 1) * E.val.rank
    ∀ {N : ℕ} (h : A.val.degree + B.val.degree = N) (ht : 0 < t)
      (hpeel : B₀.val.degree + t = N) (Ct : BlockShape t) (_ : ∀ i, Ct.size i = E.val.rank)
      {ωA : Char A.val.degree} {ωB : Char B.val.degree}
      {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree},
      Head A.val ωA LA → Head B.val ωB LB →
      ∀ {ω : Char N} {P S : 𝓡 N}, Pair A.val.degree_pos B.val.degree_pos h LA LB ω P →
        (letI := (D N).topology; IsIrreducibleSocle P.obj.representation S.obj.representation) →
        ∃ (ωI : Char B₀.val.degree) (LI : 𝓡 B₀.val.degree) (V : 𝓡 t),
          Head B₀.val ωI LI ∧ (letI := (D t).topology; V.obj.IsIrreducible) ∧
          SubPair B₀.val.degree_pos ht hpeel LI V ω S ∧
          (((a + b - 1).choose (b - 1) -
            (a + b - 1).choose (x + (a : ℤ) - y).toNat : ℕ) : ℕ∞) ≤
            kpJacquetLength (𝒢 t) (D t) hn ε Ct V := by
  intro A B B₀ t N h ht hpeel Ct hCt ωA ωB LA LB hLA hLB ω P S hP hS
  let _ : TopologicalSpace (𝒢 t).Extension := (D t).topology
  have hnum := second_peel_arithmetic (a := a) (b := b) (x := x) (y := y) htotal htouch hgap
  have hbpos := hnum.1
  let B' := E.interval y (b - 1) hbpos
  let ωI := (hex B₀).choose
  let LI := (hex B₀).choose_spec.choose
  have hLI : Head B₀.val ωI LI := (hex B₀).choose_spec.choose_spec
  let ωT := (hex B').choose
  let LT := (hex B').choose_spec.choose
  have hLT : Head B'.val ωT LT := (hex B').choose_spec.choose_spec
  have hshort : A.val.degree + B'.val.degree = t :=
    (Nat.add_mul a (b - 1) E.val.rank).symm.trans (congrArg (· * E.val.rank) hnum.2.1)
  have hExists := hcalc.exists_character_pair (x := LA) (y := LT)
    A.val.degree_pos B'.val.degree_pos hshort hLA.isIrreducible hLT.isIrreducible
  let ωU := hExists.choose
  let U := hExists.choose_spec.choose
  have hU : Pair A.val.degree_pos B'.val.degree_pos hshort LA LT ωU U := hExists.choose_spec.choose_spec
  have hend' := hnum.2.2.2.2
  have hpre' : A.Precedes B' := E.interval_precedes_interval ha hbpos hxy hend' htouch
  have hExistsSocle := hSocle hpre' hLA hLT hshort hU
  let V := hExistsSocle.choose
  have hV : IsIrreducibleSocle U.obj.representation V.obj.representation := hExistsSocle.choose_spec
  have hsmallerBound : KPForwardSegmentSocleUniformBoundAt H hn hA c hc ψ D ε (a + (b - 1)) :=
    ih (a + (b - 1)) hnum.2.2.2.1
  have hrec : (((a + (b - 1)).choose (b - 1) -
      (a + (b - 1)).choose (x + (a : ℤ) - y).toNat : ℕ) : ℕ∞) ≤
      kpJacquetLength (𝒢 t) (D t) hn ε Ct V := by
    as_aux_lemma =>
      exact hsmallerBound E ha hbpos hxy hend' htouch rfl hshort Ct hCt hLA hLT hU hV
  have hcomm : KPSegmentHeadsCommute hn hA K₀ H c D ε B₀ A := by
    as_aux_lemma =>
      exact (hsep A B₀ (E.interval_areSeparated_interval ha Nat.one_pos hend')).symm hcalc
  have hVsub : SubPair A.val.degree_pos B'.val.degree_pos hshort LA LT ωU V :=
    ⟨U, hU, SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hV⟩
  have hsub : SubPair B₀.val.degree_pos ht hpeel LI V ω S := by
    as_aux_lemma =>
      exact KPProductCalculus.forwardHeadSocle_subrepresentation_of_peel_second
        hζ H hH hn hA c hc ψ hψ D ε hcalc hcrit hfac hrevSplit E ha hb hbpos hgap hcomm
        h hshort hpeel hLA hLB hLT hLI hV.1 hVsub hP hS
  refine ⟨ωI, LI, V, hLI, hV.1, hsub, ?_⟩
  rw [← hnum.2.2.1]
  exact hrec

include hH hψ in
set_option maxHeartbeats 250000 in
/-- The two terminal peels have distinguishable singleton factors. Their contributions
to the uniform Jacquet length of the socle add by the binomial recurrence. -/
theorem kpForwardSegmentSocleUniformBoundAt
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K₀ H c D ε)
    (hex : ∀ A : Seg, ∃ (ω : Char A.val.degree) (L : 𝓡 A.val.degree), Head A.val ω L)
    (hLength : KPMetaplecticTensorJacquetLengthFor hn hA K₀ H c D ε) (m : ℕ) :
    KPForwardSegmentSocleUniformBoundAt H hn hA c hc ψ D ε m := by
  have hrev := kpHeadIsReversedSocle_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hrevSplit := kpSegmentHeadReversedSocleFor hζ H hH hn hA c hc ψ hψ D ε
  have hSocle : KPForwardSegmentHeadSocleFor hn hA K₀ H c D ε :=
    kpForwardSegmentHeadSocle hζ H hH hn hA c hc ψ hψ D ε hcrit hfac hUnique
  have hsep := kpSeparatedSegmentHeadsCommuteFor hζ H hH hn hA c hc ψ hψ D ε
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro E a b x y ha hb hxy hend htouch htotal A B N h C hC ωA ωB LA LB hLA hLB ω P S hP hS
    let _ : TopologicalSpace (𝒢 N).Extension := (D N).topology
    let j := (x + (a : ℤ) - y).toNat
    have hjA : j < a := by dsimp only [j]; omega
    have hjB : j < b := by dsimp only [j]; omega
    let A₀ := E.interval (x + ((a - 1 : ℕ) : ℤ)) 1 Nat.one_pos
    let B₀ := E.interval (y + ((b - 1 : ℕ) : ℤ)) 1 Nat.one_pos
    let d := A₀.val.degree
    let t := (b + a - 1) * E.val.rank
    have hd : 0 < d := A₀.val.degree_pos
    have ht : 0 < t := Nat.mul_pos (by omega) E.val.rank_pos
    have hdt : d + t = N := by
      change 1 * E.val.rank + (b + a - 1) * E.val.rank = N
      rw [← Nat.add_mul, show 1 + (b + a - 1) = a + b by omega, Nat.add_mul]
      exact h
    let L := BlockShape.ofPair d t hd ht hdt
    let Ct := BlockShape.uniform (b + a - 1) E.val.rank E.val.rank_pos
    let Q : BlockRefinement L := blockPairFamily (T := BlockShape) hd ht hdt A₀.val.shape Ct
    have hflatten : L.flatten Q = C := by
      apply blockShape_eq_of_size_eq E.val.rank_pos _ _ ?_ hC
      have hQ (i : Fin L.length) : ∀ k, (Q i).size k = E.val.rank := by
        change Fin 2 at i
        fin_cases i <;> exact fun _ => rfl
      intro i
      obtain ⟨⟨k, l⟩, rfl⟩ := (L.flattenBlockEquiv Q).surjective i
      rw [L.flatten_size_flattenBlockEquiv]
      exact hQ k l
    let first := (a + b - 1).choose b - (if j = 0 then 0 else (a + b - 1).choose (j - 1))
    let second := (a + b - 1).choose (b - 1) - (a + b - 1).choose j
    have hfirst : ∃ (ωI : Char d) (LI : 𝓡 d) (U : 𝓡 t),
        Head A₀.val ωI LI ∧ (letI := (D t).topology; U.obj.IsIrreducible) ∧
        SubPair hd ht hdt LI U ω S ∧
        (first : ℕ∞) ≤ FactorLength Q LI U := by
      by_cases ha' : 1 < a
      · have hapos : 0 < a - 1 := by omega
        let A' := E.interval x (a - 1) hapos
        obtain ⟨ωI, LI, hLI⟩ := hex A₀
        obtain ⟨ωT, LT, hLT⟩ := hex A'
        have hshort : A'.val.degree + B.val.degree = t := by
          change (a - 1) * E.val.rank + b * E.val.rank = (b + a - 1) * E.val.rank
          rw [← Nat.add_mul, show a - 1 + b = b + a - 1 by omega]
        obtain ⟨ωU, U, hU⟩ := hcalc.exists_character_pair A'.val.degree_pos B.val.degree_pos hshort
          hLT.isIrreducible hLB.isIrreducible
        have hUbound : ∃ V : 𝓡 t, (letI := (D t).topology; V.obj.IsIrreducible) ∧
            SubPair A'.val.degree_pos B.val.degree_pos hshort LT LB ωU V ∧
            (first : ℕ∞) ≤ kpJacquetLength (𝒢 t) (D t) hn ε Ct V := by
          let _ : TopologicalSpace (𝒢 t).Extension := (D t).topology
          by_cases hj : j = 0
          · have hgap : x + ((a - 1 : ℕ) : ℤ) < y := by dsimp only [j] at hj; omega
            have hsep' : A'.AreSeparated B := E.interval_areSeparated_interval hapos hb hgap
            have hUi := (hsep A' B hsep' ωT ωB LT LB hLT hLB hshort ωU U hU).1
            refine ⟨U, hUi, ⟨U, hU, SmoothRep.isSubrepresentation_self _⟩, ?_⟩
            have hcount := IsKPPairProduct.kpJacquetLength_eq_choose_of_segmentHeads hcalc hrev
              hLength E.val.rank_pos (A := A') (B := B) rfl rfl (C := Ct) (fun _ => rfl) hLT hLB hU
            have hchoose : (A'.val.length + B.val.length).choose A'.val.length =
                (a + b - 1).choose b := by
              change (a - 1 + b).choose (a - 1) = (a + b - 1).choose b
              rw [Nat.choose_symm_add, show a - 1 + b = a + b - 1 by omega]
            rw [hcount, hchoose]
            simp [first, hj]
          · have htouch' : y ≤ x + ((a - 1 : ℕ) : ℤ) := by dsimp only [j] at hj; omega
            have hend' : x + ((a - 1 : ℕ) : ℤ) < y + (b : ℤ) := by omega
            have hpre' : A'.Precedes B := E.interval_precedes_interval hapos hb hxy hend' htouch'
            obtain ⟨V, hV⟩ := hSocle hpre' hLT hLB hshort hU
            refine ⟨V, hV.1, ⟨U, hU, SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hV⟩, ?_⟩
            have hrec := ih (a - 1 + b) (by omega) E hapos hb
              hxy hend' htouch' rfl hshort Ct (fun _ => rfl) hLT hLB hU hV
            have hj' : (x + ((a - 1 : ℕ) : ℤ) - y).toNat = j - 1 := by dsimp only [j]; omega
            simpa only [hj', first, ite_eq_right hj, show a - 1 + b = a + b - 1 by omega] using hrec
        obtain ⟨V, hVi, hVsub, hVlen⟩ := hUbound
        have hsub := KPProductCalculus.forwardHeadSocle_subrepresentation_of_peel_first
          hζ H hH hn hA c hc ψ hψ D ε hcalc hcrit hfac hrevSplit E ha hb hapos hend
          h hshort hdt hLA hLB hLT hLI hVi hVsub hP hS
        refine ⟨ωI, LI, V, hLI, hVi, hsub, ?_⟩
        have hI := IsKPSegmentHead.kpJacquetLength_eq_one hcalc hrev
          (A := A₀) (C := Q (0 : Fin 2)) (fun _ => rfl) hLI
        unfold kpPairFactorJacquetLength
        rw [hI, one_mul]
        exact hVlen
      · have ha1 : a = 1 := by omega
        have hj0 : j = 0 := by omega
        subst a
        have hstart : x + ((1 - 1 : ℕ) : ℤ) = x := by omega
        have hLA₀ : Head A₀.val ωA LA :=
          (congrArg (fun k : ℤ => Head (E.interval k 1 Nat.one_pos).val ωA LA) hstart).mpr hLA
        refine ⟨ωA, LA, LB, hLA₀, hLB.isIrreducible,
          ⟨P, hP, SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hS⟩, ?_⟩
        have hI := IsKPSegmentHead.kpJacquetLength_eq_one hcalc hrev
          (A := A₀) (C := Q (0 : Fin 2)) (fun _ => rfl) hLA₀
        have hT : kpJacquetLength (𝒢 t) (D t) hn ε (Q (1 : Fin 2)) LB = 1 :=
          IsKPSegmentHead.kpJacquetLength_eq_one hcalc hrev
            (A := B) (C := Q (1 : Fin 2)) (fun _ => rfl) hLB
        unfold kpPairFactorJacquetLength
        rw [hI, hT, one_mul]
        simp [first, hj0, show 1 + b - 1 = b by omega]
    obtain ⟨ωI, LI, U, hLI, hUi, hsub, hL⟩ := hfirst
    have hPascal : (a + b).choose b - (a + b).choose j = first + second := by
      simpa only [Nat.add_comm b a, first, second] using choose_sub_choose_peel hjB hjA
    change (((a + b).choose b - (a + b).choose j : ℕ) : ℕ∞) ≤ _
    rw [hPascal, Nat.cast_add]
    by_cases hgap : x + (a : ℤ) + 1 < y + (b : ℤ)
    · obtain ⟨ωI', LI', V, hLI', hVi, hsub', hVlen⟩ := forwardSocle_secondContribution
        hζ H hH hn hA c hc ψ hψ D ε hcalc hcrit hfac hSocle hsep hrevSplit hex ih
        E ha hb hxy htouch htotal hgap h ht hdt Ct (fun _ => rfl) hLA hLB hP hS
      have hR : (second : ℕ∞) ≤ FactorLength Q LI' V := by
        have hI : kpJacquetLength (𝒢 d) (D d) hn ε (Q (0 : Fin 2)) LI' = 1 :=
          IsKPSegmentHead.kpJacquetLength_eq_one hcalc hrev
            (A := B₀) (C := Q (0 : Fin 2)) (fun _ => rfl) hLI'
        unfold kpPairFactorJacquetLength
        rw [hI, one_mul]
        exact hVlen
      have hLIz := (hrevSplit A₀ ωI LI hLI).isKPSegmentSocle_of_length_eq_one rfl
      have hLI'z := (hrevSplit B₀ ωI' LI' hLI').isKPSegmentSocle_of_length_eq_one rfl
      have hends : x + ((a - 1 : ℕ) : ℤ) < y + ((b - 1 : ℕ) : ℤ) := by omega
      obtain ⟨z, hz⟩ := hcalc.exists_scalarPowerValue_ne_of_singleton_intervals E hends hLIz hLI'z
      exact (add_le_add hL hR).trans ((IsSubrepresentationOfKPPairProduct.add_kpPairFactorJacquetLength_le
        hLength Q hLI.isIrreducible hLI'.isIrreducible hUi hVi hS.1 hsub hsub' z hz).trans_eq
        (congrArg (fun C' => kpJacquetLength (𝒢 N) (D N) hn ε C' S) hflatten))
    · have hj' : j = b - 1 := by dsimp only [j]; omega
      have hzero : second = 0 := by simp only [second, hj', Nat.sub_self]
      rw [hzero, Nat.cast_zero, add_zero]
      exact hL.trans ((IsSubrepresentationOfKPPairProduct.kpPairFactorJacquetLength_le hLength Q
        hLI.isIrreducible hUi hS.1 hsub).trans_eq
        (congrArg (fun C' => kpJacquetLength (𝒢 N) (D N) hn ε C' S) hflatten))

end Langlands.KazhdanPatterson
