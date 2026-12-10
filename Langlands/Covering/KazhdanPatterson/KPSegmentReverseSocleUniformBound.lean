import Langlands.Covering.KazhdanPatterson.KPSegmentPeelingIntervals
import Langlands.Covering.KazhdanPatterson.KPSegmentPairUniformJacquet
import Langlands.Covering.KazhdanPatterson.KPPairJacquetLengthBounds
import Langlands.Covering.KazhdanPatterson.KPSegmentReverseSocleEarlierPeel

/-! # The uniform Jacquet bound for the socle of a reverse segment product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)
open Classification (IsIrreducibleSocle)
open Classification.SegmentSocleJacquetReduction (blockShape_eq_of_size_eq)

attribute [local instance] trivialCoefficientAction

universe u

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

variable (hn hA K H c D ε) in
omit [NeZero n] in
/-- The uniform Jacquet lower bound for reverse products of intervals on a
common cuspidal line, at a fixed sum of the segment lengths. -/
def KPReverseSegmentSocleUniformBoundAt (m : ℕ) : Prop :=
  ∀ (E : Seg) {a b : ℕ} {x y : ℤ} (ha : 0 < a) (hb : 0 < b)
    (_ : x < y) (_ : x + (a : ℤ) < y + (b : ℤ)) (_ : y ≤ x + (a : ℤ)) (_ : a + b = m),
    let A := E.interval x a ha
    let B := E.interval y b hb
    ∀ {N : ℕ} (h : B.val.degree + A.val.degree = N)
      (C : BlockShape N) (_ : ∀ i, C.size i = E.val.rank)
      {ωA : Char A.val.degree} {ωB : Char B.val.degree}
      {ZA : 𝓡 A.val.degree} {ZB : 𝓡 B.val.degree}
      (_ : IsKPSegmentSocle hn hA K H c D ε A.val ωA ZA)
      (_ : IsKPSegmentSocle hn hA K H c D ε B.val ωB ZB)
      {ω : Char N} {P S : 𝓡 N}
      (_ : IsKPPairProduct (hn := hn) (hA := hA) B.val.degree_pos A.val.degree_pos h ZB ZA ω P)
      (_ : letI := (D N).topology; IsIrreducibleSocle P.obj.representation S.obj.representation),
      (((a + b).choose a - (a + b).choose (x + (a : ℤ) - y).toNat : ℕ) : ℕ∞) ≤
        kpJacquetLength (𝒢 N) (D N) hn ε C S

private theorem pair_flatten_has_uniform_size {N d t q : ℕ}
    (hd : 0 < d) (ht : 0 < t) (h : d + t = N)
    (C₀ : BlockShape d) (C₁ : BlockShape t)
    (h₀ : ∀ i, C₀.size i = q) (h₁ : ∀ i, C₁.size i = q) :
    ∀ i, ((BlockShape.ofPair d t hd ht h).flatten
      (blockPairFamily (T := BlockShape) hd ht h C₀ C₁)).size i = q := by
  let B := BlockShape.ofPair d t hd ht h
  let Q : BlockRefinement B := blockPairFamily (T := BlockShape) hd ht h C₀ C₁
  have hQ (j : Fin B.length) : ∀ k, (Q j).size k = q := by
    change Fin 2 at j
    fin_cases j
    · exact h₀
    · exact h₁
  intro i
  obtain ⟨⟨j, k⟩, rfl⟩ := (B.flattenBlockEquiv Q).surjective i
  rw [B.flatten_size_flattenBlockEquiv]
  exact hQ j k

set_option maxHeartbeats 900000 in
/-- Peeling the two first members gives the binomial lower bound for the
uniform Jacquet length of the irreducible socle. -/
theorem KPProductCalculus.reverseSegmentSocleUniformBoundAt
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hhead : KPSegmentHeadSupportFor hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε)
    (hsep : ∀ A B : Seg, B.val.rank = A.val.rank → A.AreSeparated B →
      KPSegmentsCommute hn hA K H c D ε A B)
    (hLength : KPMetaplecticTensorJacquetLengthFor hn hA K H c D ε) (m : ℕ) :
    KPReverseSegmentSocleUniformBoundAt hn hA K H c D ε m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro E a b x y ha hb hxy hend htouch htotal A B N h C hC ωA ωB ZA ZB hZA hZB ω P S hP hS
    let _ : TopologicalSpace (𝒢 N).Extension := (D N).topology
    let j := (x + (a : ℤ) - y).toNat
    have hjA : j < a := by dsimp only [j]; omega
    have hjB : j < b := by dsimp only [j]; omega
    have hpre : A.Precedes B := E.interval_precedes_interval ha hb hxy hend htouch
    let A₀ := E.interval x 1 Nat.one_pos
    let B₀ := E.interval y 1 Nat.one_pos
    let d := B₀.val.degree
    let t := (a + b - 1) * E.val.rank
    have hd : 0 < d := B₀.val.degree_pos
    have ht : 0 < t := Nat.mul_pos (by omega) E.val.rank_pos
    have hdt : d + t = N := by
      change 1 * E.val.rank + (a + b - 1) * E.val.rank = N
      rw [← Nat.add_mul, show 1 + (a + b - 1) = b + a by omega, Nat.add_mul]
      exact h
    let L := BlockShape.ofPair d t hd ht hdt
    let Ct := BlockShape.uniform (a + b - 1) E.val.rank E.val.rank_pos
    let Q : BlockRefinement L := blockPairFamily (T := BlockShape) hd ht hdt B₀.val.shape Ct
    have hflatten : L.flatten Q = C :=
      blockShape_eq_of_size_eq E.val.rank_pos _ _
        (pair_flatten_has_uniform_size hd ht hdt B₀.val.shape Ct (fun _ => rfl) (fun _ => rfl)) hC
    let later := (a + b - 1).choose a - (if j = 0 then 0 else (a + b - 1).choose (j - 1))
    let earlier := (a + b - 1).choose (a - 1) - (a + b - 1).choose j
    have hlater : ∃ (ωI : Char d) (ZI : 𝓡 d) (U : 𝓡 t),
        IsKPSegmentSocle hn hA K H c D ε B₀.val ωI ZI ∧
        (letI := (D t).topology; U.obj.IsIrreducible) ∧
        IsSubrepresentationOfKPPairProduct (hn := hn) (hA := hA) hd ht hdt ZI U ω S ∧
        (later : ℕ∞) ≤ kpPairFactorJacquetLength (hn := hn) Q ZI U := by
      by_cases hb' : 1 < b
      · let B' := B.terminal 1 hb'
        obtain ⟨ωI, ZI, hZI⟩ := hex B₀
        obtain ⟨ωT, ZT, hZT⟩ := hex B'
        have hshort : B'.val.degree + A.val.degree = t := by
          change (b - 1) * E.val.rank + a * E.val.rank = (a + b - 1) * E.val.rank
          rw [← Nat.add_mul, show b - 1 + a = a + b - 1 by omega]
        obtain ⟨ωU, U, hU⟩ := hcalc.exists_character_pair B'.val.degree_pos A.val.degree_pos hshort
          hZT.isIrreducible hZA.isIrreducible
        have hUbound : ∃ V : 𝓡 t, (letI := (D t).topology; V.obj.IsIrreducible) ∧
            IsSubrepresentationOfKPPairProduct (hn := hn) (hA := hA)
              B'.val.degree_pos A.val.degree_pos hshort ZT ZA ωU V ∧
            (later : ℕ∞) ≤ kpJacquetLength (𝒢 t) (D t) hn ε Ct V := by
          let _ : TopologicalSpace (𝒢 t).Extension := (D t).topology
          have hbpos : 0 < b - 1 := by omega
          by_cases hj : j = 0
          · have hgap : x + (a : ℤ) < y + 1 := by dsimp only [j] at hj; omega
            have hsep' : A.AreSeparated B' :=
              E.interval_areSeparated_interval ha hbpos hgap
            have hswap := (Nat.add_comm _ _).trans hshort
            obtain ⟨U', hU'⟩ := hcalc.exists_pair_swap B'.val.degree_pos A.val.degree_pos
              hshort hswap hZT.isIrreducible hZA.isIrreducible hU
            have hUi := (hsep A B' rfl hsep' ωA ωT ZA ZT hZA hZT
              hswap hshort ωU U' U hU' hU).2.1
            refine ⟨U, hUi, ⟨U, hU, SmoothRep.isSubrepresentation_self _⟩, ?_⟩
            have hcount := IsKPPairProduct.kpJacquetLength_eq_choose hcalc hLength E.val.rank_pos
              (A := B') (B := A) rfl rfl (C := Ct) (fun _ => rfl) hZT hZA hU
            have hchoose : (B'.val.length + A.val.length).choose B'.val.length =
                (a + b - 1).choose a := by
              change (b - 1 + a).choose (b - 1) = (a + b - 1).choose a
              rw [Nat.choose_symm_add, show b - 1 + a = a + b - 1 by omega]
            rw [hcount, hchoose]
            simp [later, hj]
          · have htouch' : y + 1 ≤ x + (a : ℤ) := by dsimp only [j] at hj; omega
            have hend' : x + (a : ℤ) < y + 1 + ((b - 1 : ℕ) : ℤ) := by omega
            have hxy' : x < y + 1 := by omega
            have hpre' : A.Precedes B' := E.interval_precedes_interval ha hbpos hxy' hend' htouch'
            obtain ⟨V, hV⟩ := IsKPPairProduct.exists_isIrreducibleSocle_of_reversed_precedes
              hcrit hfac hhead hUnique hpre' hZA hZT hshort hU
            refine ⟨V, hV.1, ⟨U, hU, SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hV⟩, ?_⟩
            have hrec := ih (a + (b - 1)) (by omega) E ha hbpos
              hxy' hend' htouch' rfl hshort Ct (fun _ => rfl) hZA hZT hU hV
            have hj' : (x + (a : ℤ) - (y + 1)).toNat = j - 1 := by dsimp only [j]; omega
            simpa only [hj', later, ite_eq_right hj, show a + (b - 1) = a + b - 1 by omega]
              using hrec
        obtain ⟨V, hVi, hVsub, hVlen⟩ := hUbound
        refine ⟨ωI, ZI, V, hZI, hVi,
          hcalc.socle_isSubrepresentationOf_pair_of_peel_later hcrit hfac hhead hUnique hpre hb'
            hZA hZB hZI hZT hshort h hdt hVi hVsub hP hS, ?_⟩
        have hI := IsKPSegmentSocle.kpJacquetLength_eq_one hcalc
          (A := B₀) (C := Q (0 : Fin 2)) (fun _ => rfl) hZI
        unfold kpPairFactorJacquetLength
        rw [hI, one_mul]
        exact hVlen
      · have hb1 : b = 1 := by omega
        -- With a singleton later segment, the original embedding is the later peel.
        have hj0 : j = 0 := by omega
        subst b
        refine ⟨ωB, ZB, ZA, hZB, hZA.isIrreducible,
          ⟨P, hP, SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hS⟩, ?_⟩
        have hI := IsKPSegmentSocle.kpJacquetLength_eq_one hcalc
          (A := B) (C := Q (0 : Fin 2)) (fun _ => rfl) hZB
        have hT : kpJacquetLength (𝒢 t) (D t) hn ε (Q (1 : Fin 2)) ZA = 1 :=
          IsKPSegmentSocle.kpJacquetLength_eq_one hcalc
          (A := A) (C := Q (1 : Fin 2)) (fun _ => rfl) hZA
        unfold kpPairFactorJacquetLength
        rw [hI, hT, one_mul]
        simp [later, hj0]
    obtain ⟨ωI, ZI, U, hZI, hUi, hsub, hL⟩ := hlater
    have hPascal := choose_sub_choose_peel hjA hjB
    change (((a + b).choose a - (a + b).choose j : ℕ) : ℕ∞) ≤ _
    rw [hPascal, Nat.cast_add]
    change (later : ℕ∞) + (earlier : ℕ∞) ≤ _
    by_cases hgap : x + 1 < y
    · have ha' : 1 < a := by omega
      let A' := A.terminal 1 ha'
      obtain ⟨ωI', ZI', hZI'⟩ := hex A₀
      obtain ⟨ωT, ZT, hZT⟩ := hex A'
      have hshort : B.val.degree + A'.val.degree = t := by
        change b * E.val.rank + (a - 1) * E.val.rank = (a + b - 1) * E.val.rank
        rw [← Nat.add_mul, show b + (a - 1) = a + b - 1 by omega]
      obtain ⟨ωU', U', hU'⟩ := hcalc.exists_character_pair B.val.degree_pos A'.val.degree_pos hshort
        hZB.isIrreducible hZT.isIrreducible
      have hapos : 0 < a - 1 := by omega
      have hend' : x + 1 + ((a - 1 : ℕ) : ℤ) < y + (b : ℤ) := by omega
      have htouch' : y ≤ x + 1 + ((a - 1 : ℕ) : ℤ) := by omega
      have hpre' : A'.Precedes B := E.interval_precedes_interval hapos hb hgap hend' htouch'
      obtain ⟨V, hV⟩ := IsKPPairProduct.exists_isIrreducibleSocle_of_reversed_precedes
        hcrit hfac hhead hUnique hpre' hZT hZB hshort hU'
      have hrec := ih ((a - 1) + b) (by omega) E hapos hb (x := x + 1) (y := y)
        hgap hend' htouch' rfl hshort Ct (fun _ => rfl) hZT hZB hU' hV
      have hj' : (x + 1 + ((a - 1 : ℕ) : ℤ) - y).toNat = j := by dsimp only [j]; omega
      have hR : (earlier : ℕ∞) ≤ kpPairFactorJacquetLength (hn := hn) Q ZI' V := by
        have hI : kpJacquetLength (𝒢 d) (D d) hn ε (Q (0 : Fin 2)) ZI' = 1 :=
          IsKPSegmentSocle.kpJacquetLength_eq_one hcalc
          (A := A₀) (C := Q (0 : Fin 2)) (fun _ => rfl) hZI'
        unfold kpPairFactorJacquetLength
        rw [hI, one_mul]
        change (earlier : ℕ∞) ≤ kpJacquetLength (𝒢 t) (D t) hn ε Ct V
        simpa only [earlier, hj', show a - 1 + b = a + b - 1 by omega] using hrec
      have hcond : KPSegmentEarlierPeelCondition A B ha' :=
        ⟨hsep A₀ B rfl (E.interval_areSeparated_interval Nat.one_pos hb hgap),
          fun i => E.interval_memberWeakClass_ne_terminal_first ha hb ha' hgap i.val⟩
      have hVsub : IsSubrepresentationOfKPPairProduct (hn := hn) (hA := hA)
          B.val.degree_pos A'.val.degree_pos hshort ZB ZT ωU' V := by
        let _ : TopologicalSpace (𝒢 t).Extension := (D t).topology
        exact ⟨U', hU', SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hV⟩
      have hsub' := hcalc.socle_isSubrepresentationOf_pair_of_peel_earlier
        hcrit hfac hhead hUnique hpre ha' hcond hZA hZB hZI' hZT hshort h hdt hV.1 hVsub hP hS
      obtain ⟨z, hz⟩ := hcalc.exists_scalarPowerValue_ne_of_singleton_intervals E hxy hZI' hZI
      exact (add_le_add hL hR).trans ((IsSubrepresentationOfKPPairProduct.add_kpPairFactorJacquetLength_le
        hLength Q hZI.isIrreducible hZI'.isIrreducible hUi hV.1 hS.1 hsub hsub' z hz.symm).trans_eq
        (congrArg (fun C' => kpJacquetLength (𝒢 N) (D N) hn ε C' S) hflatten))
    · have hj' : j = a - 1 := by dsimp only [j]; omega
      have hzero : earlier = 0 := by simp only [earlier, hj', Nat.sub_self]
      rw [hzero, Nat.cast_zero, add_zero]
      exact hL.trans ((IsSubrepresentationOfKPPairProduct.kpPairFactorJacquetLength_le hLength Q
        hZI.isIrreducible hUi hS.1 hsub).trans_eq
        (congrArg (fun C' => kpJacquetLength (𝒢 N) (D N) hn ε C' S) hflatten))

end Langlands.KazhdanPatterson
