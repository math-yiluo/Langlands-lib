import Langlands.Covering.KazhdanPatterson.KPCenteredSegmentHeadProduct
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorJacquetLengthProof
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductWeakSupport
import Langlands.Covering.KazhdanPatterson.KPSingletonClassProduct
import Langlands.Covering.KazhdanPatterson.KPTripleJacquetCut

/-! # The initial singleton and the head of a two-member segment -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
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

set_option maxHeartbeats 800000 in
private theorem scalarModulus_weakClassAt_strictMono
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (t : Fˣ)
    (ht : 1 < LocalField.residueNormalizedAbsoluteValue F (t : F)) :
    StrictMono (fun a : ℤ => ‖kpWeakClassScalarValue hn K H c D ε hA t (Δ.weakClassAt a)‖) := by
  let baseNorm := ‖scalarPowerClassValue (fun s => G s) D n t Δ.baseClass‖
  let u := (LocalField.residueNormalizedAbsoluteValue F (t : F)) ^ (n * Δ.val.rank)
  have hvalue (a : ℤ) : ‖kpWeakClassScalarValue hn K H c D ε hA t (Δ.weakClassAt a)‖ =
      baseNorm * u ^ (Δ.val.exponent * (a : ℝ)) := by
    change ‖scalarPowerClassValue (fun s => G s) D n t
      ((Δ.interval a 1 Nat.one_pos).memberClass 0)‖ = _
    have h := (Δ.interval a 1 Nat.one_pos).norm_memberScalarValue t 0
    change ‖scalarPowerClassValue (fun s => G s) D n t
      ((Δ.interval a 1 Nat.one_pos).memberClass 0)‖ =
      baseNorm * u ^ (Δ.val.exponent * ((a : ℝ) + (0 : ℕ))) at h
    rwa [Nat.cast_zero, add_zero] at h
  have hbase : 0 < baseNorm := by
    let : TopologicalSpace (G Δ.val.rank).Extension := (D Δ.val.rank).topology
    exact norm_pos_iff.mpr ((scalarPowerClassValue_acts (fun s => G s) D n hA Δ.val.rank t
      Δ.val.base.obj Δ.property.1.1).1)
  have hpow : 1 < u :=
    one_lt_pow₀ ht (Nat.mul_ne_zero (NeZero.ne n) Δ.val.rank_pos.ne')
  intro a b hab
  change ‖kpWeakClassScalarValue hn K H c D ε hA t (Δ.weakClassAt a)‖ <
    ‖kpWeakClassScalarValue hn K H c D ε hA t (Δ.weakClassAt b)‖
  rw [hvalue a, hvalue b]
  have hcast : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  exact mul_lt_mul_of_pos_left
    (Real.rpow_lt_rpow_of_exponent_lt hpow (mul_lt_mul_of_pos_left hcast Δ.property.2.1)) hbase

omit [NeZero n] in
set_option maxHeartbeats 200000 in
private theorem weakSupportMultiset_interval
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (a : ℤ) (k : ℕ) (hk : 0 < k) :
    (Δ.interval a k hk).weakSupportMultiset =
      (List.ofFn (fun i : Fin k => Δ.weakClassAt (a + (i : ℕ))) : Multiset _) := by
  rw [KPCuspidalSegment.weakSupportMultiset, Fin.univ_val_map]
  congr 2
  funext i
  exact (Δ.interval a k hk).memberWeakClass_eq_weakClassAt i

set_option maxHeartbeats 600000 in
private theorem exists_pairProduct
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (h : p + q = r) (X : 𝓡 p) (Y : 𝓡 q)
    (hX : letI := (D p).topology; X.obj.IsIrreducible)
    (hY : letI := (D q).topology; Y.obj.IsIrreducible) :
    ∃ (ω : Subgroup.center (G r).Extension →* ℂˣ) (P : 𝓡 r),
      IsKPPairProduct (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
        hp hq h X Y ω P := by
  let hr : 0 < r := by omega
  let B := BlockShape.ofPair p q hp hq h
  let π := blockPairFamily (T := fun s => 𝓡 s) hp hq h X Y
  obtain ⟨m, -⟩ := hcalc.mapData r hr B
  obtain ⟨ω, τ, hτ⟩ := exists_isGenuineMetaplecticTensorProduct_some_centralCharacter
    B n (G r) hn (D r) ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i))
    Nat.two_pos π (blockPairFamily_isIrreducible (D := D) hp hq h X Y hX hY)
    hr hcalc.skew hcalc.radical (hcalc.torus r) (fun i => hcalc.torus (B.size i))
  exact ⟨ω, _, IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct hτ⟩

set_option maxHeartbeats 1300000 in
private theorem pairProduct_has_weakCuspidalSupport
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {p q r : ℕ} (hp : 0 < p) (hq : 0 < q) (h : p + q = r)
    {X : 𝓡 p} {Y : 𝓡 q}
    (hX : letI := (D p).topology; X.obj.IsIrreducible)
    (hY : letI := (D q).topology; Y.obj.IsIrreducible)
    {SX SY : Multiset (KPWeakClass hn K H c D ε)}
    (hSX : IsKPWeakCuspidalSupport hn hA K H c D ε X SX)
    (hSY : IsKPWeakCuspidalSupport hn hA K H c D ε Y SY)
    {ω : Subgroup.center (G r).Extension →* ℂˣ} {P : 𝓡 r}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
      hp hq h X Y ω P)
    (hPirr : letI := (D r).topology; P.obj.IsIrreducible) :
    IsKPWeakCuspidalSupport hn hA K H c D ε P (SX + SY) := by
  let : TopologicalSpace (G r).Extension := (D r).topology
  let hr : 0 < r := by omega
  obtain ⟨C, τ, hτirr, hτq, hsub, -⟩ := (kpCuspidalSupport F r n (G r) (D r) hn ε).1 P hPirr
  have hC := CuspidalSupport.length_pos_of_pos C hr
  obtain ⟨m, -⟩ := hcalc.mapData r hr C
  have hτad := leviPreimage_isAdmissible_of_isIrreducible (G r) (D r) hn C τ.obj hτirr
  obtain ⟨ρ, ω', hρ, hτ⟩ := exists_isGenuineMetaplecticTensorProduct_of_isAdmissible
    C n (G r) hn (D r) ε (fun i => K (C.size i)) H c m hA (fun i => D (C.size i)) hC τ hτirr hτad
  have hSupport := isKPWeakCuspidalSupport_of_datum hn hA K H c D ε C hC P m ω' ρ hρ τ hτ hτq hsub
  let B := BlockShape.ofPair p q hp hq h
  let π := blockPairFamily (T := fun s => 𝓡 s) hp hq h X Y
  let S : Fin B.length → Multiset (KPWeakClass hn K H c D ε) := ![SX, SY]
  have hS (i : Fin B.length) : IsKPWeakCuspidalSupport hn hA K H c D ε (π i) (S i) := by
    obtain ⟨i, hi⟩ := i
    change i < 2 at hi
    interval_cases i
    · exact hSX
    · exact hSY
  have hSelf : P.obj.IsSubrepresentation P.obj := ⟨𝟙 _, fun _ _ he => he⟩
  have he := IsKPInducedProduct.weakCuspidalSupport_eq_sum_of_subrepresentation hcalc hr
    (blockPairFamily_isIrreducible (D := D) hp hq h X Y hX hY) hS hP hPirr hSelf hSupport
  have hSum : (∑ i, S i) = SX + SY := Fin.sum_univ_two _
  exact (he.trans hSum) ▸ hSupport

variable (hn hA K H c D ε) in
omit [NeZero n] in
/-- Irreducibility of the ordered product of the heads of `[a,a]` and `[a,a+1]`
on any cuspidal line. -/
def HasKPInitialSingletonHeadProducts : Prop :=
  ∀ (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (a : ℤ),
    let A := Δ.interval a 1 Nat.one_pos
    let B := Δ.interval a 2 (by decide)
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

end General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty)
  {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1} {c : ℤ}
  {hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F)}
  {ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F}
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  {D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "K₀" => fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "G₀" s:max => CentralTwoCocycle.pointwiseMul (K₀ s) (determinantTwist H c)
local notation "𝓡₀" s:max => KPFamilyRep K₀ H c ε D s

include hH hψ in
set_option maxHeartbeats 2000000 in
private theorem isIrreducible_leftPair_of_rightJacquet
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    {p q d z w r : ℕ} (hp : 0 < p) (hq : 0 < q) (hd : 0 < d)
    (hz : q + d = z) (hw : p + q = w) (hPdeg : p + z = r)
    (X : 𝓡₀ p) (Y : 𝓡₀ q) (V : 𝓡₀ d) (Z : 𝓡₀ z)
    (hX : letI := (D p).topology; X.obj.IsIrreducible)
    (hY : letI := (D q).topology; Y.obj.IsIrreducible)
    (hV : letI := (D d).topology; V.obj.IsIrreducible)
    (hZirr : letI := (D z).topology; Z.obj.IsIrreducible)
    (hVsup : IsKPWeakCuspidalSupport hn hA K₀ H c D ε V {kpWeakClassOf hn K₀ H c D ε V hV})
    {mZ : KPShapeComparison (K := K₀) (H := H) (c := c) (BlockShape.ofPair q d hq hd hz)}
    {ωZ : Subgroup.center (G₀ z).Extension →* ℂˣ}
    (hZ : IsGenuineMetaplecticTensorProduct (BlockShape.ofPair q d hq hd hz) n (G₀ z) hn (D z) ε
      (fun k => K₀ ((BlockShape.ofPair q d hq hd hz).size k)) H c mZ hA
      (fun k => D ((BlockShape.ofPair q d hq hd hz).size k)) Nat.two_pos
      (blockPairFamily (T := fun s => 𝓡₀ s) hq hd hz Y V) ωZ
      ((kpNormalizedJacquet (G₀ z) (D z) hn ε (BlockShape.ofPair q d hq hd hz)).obj Z))
    {ωP : Subgroup.center (G₀ r).Extension →* ℂˣ} {P : 𝓡₀ r}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) (K := K₀) (H := H) (c := c) (D := D)
      (ε := ε) hp (by omega) hPdeg X Z ωP P)
    (hPirr : letI := (D r).topology; P.obj.IsIrreducible)
    {rest : Multiset (KPWeakClass hn K₀ H c D ε)} {a : Fˣ} {b : ℝ}
    (hU : IsKPWeakCuspidalSupport hn hA K₀ H c D ε P ({kpWeakClassOf hn K₀ H c D ε V hV} + rest))
    (hcut : HasKPWeakSupportScalarCut hn K₀ H c D ε hA d d a b
      {kpWeakClassOf hn K₀ H c D ε V hV} rest)
    {ωW : Subgroup.center (G₀ w).Extension →* ℂˣ} {W : 𝓡₀ w}
    (hW : IsKPPairProduct (hn := hn) (hA := hA) (K := K₀) (H := H) (c := c) (D := D)
      (ε := ε) hp hq hw X Y ωW W) :
    letI := (D w).topology
    W.obj.IsIrreducible := by
  subst z
  subst w
  let h := (Nat.add_assoc p q d).trans hPdeg
  refine isIrreducible_leftProduct_of_rightJacquet hn K₀ H c D ε hA hp hq hd h hcalc hfac
    X Y V Z hX hY hV hVsup mZ ωZ hZ ?_ hP hPirr hU hcut hW
  intro m ω τ ht
  have hLength := kpMetaplecticTensorJacquetLength F n hζ hn hA H hH c hc ψ hψ D ε (r := r)
  let hzpos := Nat.add_pos_left hq d
  let π := blockPairFamily (T := fun s => 𝓡₀ s) hp hzpos hPdeg X Z
  exact hLength (BlockShape.ofPair p (q + d) hp hzpos hPdeg) Nat.two_pos
    (rightTripleRefinement hp hq hd h) m π ω τ
    (blockPairFamily_isIrreducible (D := D) hp hzpos hPdeg X Z hX hZirr) ht

include hH hψ in
set_option maxHeartbeats 3200000 in
/-- On one cuspidal line, the ordered product of the heads of `[a,a]` and `[a,a+1]`
is irreducible. -/
theorem isIrreducible_initialSingletonHeadPair
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε) :
    HasKPInitialSingletonHeadProducts hn hA K₀ H c D ε := by
  intro Δ a A Yseg ωX ωY X Y hLX hLY w hw ωW W hW
  let Zseg := Δ.interval (a - 1) 3 (by decide)
  let Vseg := Zseg.initial 1 Nat.one_pos
  let Tseg := Zseg.terminal 1 (by decide : 1 < 3)
  let θ := Zseg.val.reverse
  have ha₁ : a - 1 + 1 = a := by omega
  have ha₂ : a - 1 + 2 = a + 1 := by omega
  let HeadAt (b : ℤ) := IsKPSegmentHead hn hA K₀ H c D ε (Δ.interval b 2 (by decide)).val ωY Y
  have hLT : IsKPSegmentHead hn hA K₀ H c D ε Tseg.val ωY Y :=
    (congrArg HeadAt ha₁).mpr hLY
  obtain ⟨ωZ, -, Z, -, hLZ⟩ := KPCuspidalSegment.exists_socle_head_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead Zseg
  obtain ⟨ωV, -, V, -, hLV⟩ := KPCuspidalSegment.exists_socle_head_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead Vseg
  have hX := A.head_isIrreducible ωX X hLX
  have hY := Yseg.head_isIrreducible ωY Y hLY
  have hZ := Zseg.head_isIrreducible ωZ Z hLZ
  obtain ⟨hV, hVclass⟩ := hcalc.headChoice_hasSingletonMemberClass Vseg V ⟨ωV, hLV⟩ rfl
  have hVcls : kpWeakClassOf hn K₀ H c D ε V hV = Δ.weakClassAt (a - 1) := hVclass
  let r := A.val.degree + Zseg.val.degree
  have hPdeg : A.val.degree + Zseg.val.degree = r := rfl
  obtain ⟨ωP, P, hP⟩ := exists_pairProduct hcalc A.val.degree_pos Zseg.val.degree_pos hPdeg
    X Z hX hZ
  have hmid : A.val.twiceMidpoint = Zseg.val.twiceMidpoint := by
    change 2 * a + 1 - 1 = 2 * (a - 1) + 3 - 1
    omega
  have hPirr := isIrreducible_centeredSegmentHeadPair hζ hH hψ hcrit hfac Δ
    Nat.one_pos (by decide : 0 < 3) hmid (by omega) hLX hLZ hPdeg hP
  have hStartY : Tseg.val.reverse.start = θ.start := by
    change -(a - 1 + 1 + 2 - 1) = -(a - 1 + 3 - 1)
    omega
  have hStartV : Vseg.val.reverse.start = θ.start + (2 : ℕ) := by
    change -(a - 1 + 1 - 1) = -(a - 1 + 3 - 1) + 2
    omega
  have hReverseZ := Zseg.val.reverse_isKPSegmentSocle_of_kpHead hζ hn hA H hH c hc ψ hψ D ε
    Δ.property.1.1 Δ.property.1.2 Δ.property.2 ωZ Z hLZ
  have hReverseY := Tseg.val.reverse_isKPSegmentSocle_of_kpHead hζ hn hA H hH c hc ψ hψ D ε
    Δ.property.1.1 Δ.property.1.2 Δ.property.2 ωY Y hLT
  have hReverseV := Vseg.val.reverse_isKPSegmentSocle_of_kpHead hζ hn hA H hH c hc ψ hψ D ε
    Δ.property.1.1 Δ.property.1.2 Δ.property.2 ωV V hLV
  have hl : 2 + 1 = θ.length := rfl
  have hz : Yseg.val.degree + Vseg.val.degree = Zseg.val.degree := θ.split_degree_add 2 1 hl
  let mZ := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ Zseg.val.degree_pos
    (θ.splitShape 2 1 (by decide) Nat.one_pos hl)
  have htZ := θ.split_jacquet_tensor hn hA K₀ H c ε D 2 1 (by decide) Nat.one_pos hl
    Tseg.val.reverse.start Vseg.val.reverse.start hStartY hStartV
    (fun hs B => hcalc.mapData _ hs B) hcalc.skew hcalc.radical hcalc.torus
    Δ.property.1.1 Δ.property.1.2 Δ.val.exponent Δ.property.2 (Or.inr rfl)
    ωZ Z hReverseZ ωY ωV Y V hReverseY hReverseV mZ
  have hSX := hLX.has_weakCuspidalSupport hζ H hH hn hA c hc ψ hψ D ε hfac A
  have hSZ := hLZ.has_weakCuspidalSupport hζ H hH hn hA c hc ψ hψ D ε hfac Zseg
  have hSV := hLV.has_weakCuspidalSupport hζ H hH hn hA c hc ψ hψ D ε hfac Vseg
  have hS := pairProduct_has_weakCuspidalSupport hcalc A.val.degree_pos Zseg.val.degree_pos
    hPdeg hX hZ hSX hSZ hP hPirr
  have hAs : A.weakSupportMultiset = {Δ.weakClassAt a} := by
    simpa [List.ofFn_succ] using weakSupportMultiset_interval Δ a 1 Nat.one_pos
  have hVs : Vseg.weakSupportMultiset = {Δ.weakClassAt (a - 1)} := by
    change (Δ.interval (a - 1) 1 Nat.one_pos).weakSupportMultiset = _
    simpa [List.ofFn_succ] using weakSupportMultiset_interval Δ (a - 1) 1 Nat.one_pos
  have hZs : Zseg.weakSupportMultiset =
      ({Δ.weakClassAt (a - 1)} + ({Δ.weakClassAt a} + {Δ.weakClassAt (a + 1)})) := by
    have hList : Zseg.weakSupportMultiset =
        ([Δ.weakClassAt (a - 1), Δ.weakClassAt a, Δ.weakClassAt (a + 1)] : Multiset _) := by
      simpa [List.ofFn_succ, ha₁, ha₂] using
        weakSupportMultiset_interval Δ (a - 1) 3 (by decide)
    exact hList.trans rfl
  let v := kpWeakClassOf hn K₀ H c D ε V hV
  let rest : Multiset (KPWeakClass hn K₀ H c D ε) :=
    {Δ.weakClassAt a} + ({Δ.weakClassAt a} + {Δ.weakClassAt (a + 1)})
  have hVsup : IsKPWeakCuspidalSupport hn hA K₀ H c D ε V {v} := by
    rw [show v = Δ.weakClassAt (a - 1) from hVcls, ← hVs]
    exact hSV
  have hU : IsKPWeakCuspidalSupport hn hA K₀ H c D ε P ({v} + rest) := by
    have he : A.weakSupportMultiset + Zseg.weakSupportMultiset = {v} + rest := by
      rw [hAs, hZs, show v = Δ.weakClassAt (a - 1) from hVcls]
      dsimp only [rest]
      ac_rfl
    exact he ▸ hS
  obtain ⟨t, ht⟩ := exists_scalar_abs_lt_one (F := F)
  have htinv : 1 < LocalField.residueNormalizedAbsoluteValue F (↑(t⁻¹) : F) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact (one_lt_inv₀ ((LocalField.residueNormalizedAbsoluteValue F).pos_iff.mpr t.ne_zero)).mpr ht
  let normAt (x : KPWeakClass hn K₀ H c D ε) :=
    ‖kpWeakClassScalarValue hn K₀ H c D ε hA t⁻¹ x‖
  have hmono := scalarModulus_weakClassAt_strictMono Δ t⁻¹ htinv
  have hd : Vseg.val.degree = Δ.val.rank := Nat.one_mul _
  have hcut : HasKPWeakSupportScalarCut hn K₀ H c D ε hA Vseg.val.degree Vseg.val.degree
      t⁻¹ (normAt v) {v} rest := by
    refine ⟨Vseg.val.degree_pos,
      norm_pos_iff.mpr (kpWeakClassScalarValue_ne_zero hn K₀ H c D ε hA _ _),
      by rw [Multiset.card_singleton, Nat.one_mul], ?_, ?_⟩
    · intro x hx
      obtain rfl := Multiset.mem_singleton.mp hx
      exact ⟨rfl, rfl⟩
    · intro x hx
      simp only [rest, Multiset.mem_add, Multiset.mem_singleton] at hx
      have hFirst : normAt v < normAt (Δ.weakClassAt a) :=
        (congrArg normAt hVcls).trans_lt (hmono (by omega : a - 1 < a))
      have hNext : normAt v < normAt (Δ.weakClassAt (a + 1)) :=
        (congrArg normAt hVcls).trans_lt (hmono (by omega : a - 1 < a + 1))
      rcases hx with rfl | rfl | rfl
      · exact ⟨hd.symm, hFirst⟩
      · exact ⟨hd.symm, hFirst⟩
      · exact ⟨hd.symm, hNext⟩
  exact isIrreducible_leftPair_of_rightJacquet hζ hH hψ hcalc hfac A.val.degree_pos
    Yseg.val.degree_pos Vseg.val.degree_pos hz hw hPdeg X Y V Z hX hY hV hZ hVsup htZ
    hP hPirr hU hcut hW

end Langlands.KazhdanPatterson
