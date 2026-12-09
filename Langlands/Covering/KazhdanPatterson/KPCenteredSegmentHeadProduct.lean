import Langlands.Covering.KazhdanPatterson.KPSegmentHeadRealUnitarization
import Langlands.Covering.KazhdanPatterson.KPSegmentNestedCommutation
import Langlands.Covering.KazhdanPatterson.KPSegmentForwardHeadSocle
import Langlands.Covering.KazhdanPatterson.KPSegmentCommutationDuality
import Langlands.Covering.KazhdanPatterson.KPUnitaryTwistJacquetIrreducibility

/-! # Products of centered segment heads on one cuspidal line -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

universe u v

attribute [local instance] trivialCoefficientAction

/-- Twice the midpoint of the integer interval indexing the members of a segment. -/
def KPSegment.twiceMidpoint
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : Type u} [CommGroup A]
    {G : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) A}
    {D : ∀ s, LocalSplitData (projection (G s))} {ε : FaithfulCoefficientCharacter A}
    (Δ : KPSegment.{u, u, v} G D ε) : ℤ :=
  2 * Δ.start + (Δ.length : ℤ) - 1

section Line

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "𝓡" s:max => KPFamilyRep K H c ε D s

private theorem pair_twist {p q N : ℕ} (hp : 0 < p) (hq : 0 < q) (h : p + q = N)
    {X : 𝓡 p} {Y : 𝓡 q} (s : ℝ)
    (hadmX : letI := (D p).topology; X.obj.IsAdmissible)
    (hadmY : letI := (D q).topology; Y.obj.IsAdmissible)
    (huX : letI := (D p).topology
      IsUnitarizable (Langlands.twist (kpRealPowerCharacter (projection (𝒢 p)) s)
        X.obj.representation))
    (huY : letI := (D q).topology
      IsUnitarizable (Langlands.twist (kpRealPowerCharacter (projection (𝒢 q)) s)
        Y.obj.representation)) :
    HasAdmissibleUnitaryKPBlockRealTwist (BlockShape.ofPair p q hp hq h)
      (blockPairFamily (T := fun r => 𝓡 r) hp hq h X Y) s := by
  let C (r : ℕ) (Z : 𝓡 r) : Prop :=
    letI := (D r).topology
    Z.obj.IsAdmissible ∧ IsUnitarizable
      (Langlands.twist (kpRealPowerCharacter (projection (𝒢 r)) s) Z.obj.representation)
  intro i
  obtain ⟨hadm, hu⟩ := blockPairFamily_pred C hp hq h ⟨hadmX, huX⟩ ⟨hadmY, huY⟩ i
  let r := (BlockShape.ofPair p q hp hq h).size i
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  exact ⟨(SmoothRep.isAdmissible_twist_iff _
    (isOpen_ker_kpRealPowerCharacter (projection (𝒢 r)) (D r).continuous_projection s) _).mpr
      hadm, hu⟩

private theorem pair_irreducible {p q N : ℕ} (hp : 0 < p) (hq : 0 < q) (h : p + q = N)
    {X : 𝓡 p} {Y : 𝓡 q} {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P : 𝓡 N}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) hp hq h X Y ω P)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hiX : letI := (D p).topology; X.obj.IsIrreducible)
    (hiY : letI := (D q).topology; Y.obj.IsIrreducible)
    (havoid : KPPairJacquetHeadAvoidance hn hA K H c D ε X Y)
    (s : ℝ) (hadmX : letI := (D p).topology; X.obj.IsAdmissible)
    (hadmY : letI := (D q).topology; Y.obj.IsAdmissible)
    (huX : letI := (D p).topology
      IsUnitarizable (Langlands.twist (kpRealPowerCharacter (projection (𝒢 p)) s)
        X.obj.representation))
    (huY : letI := (D q).topology
      IsUnitarizable (Langlands.twist (kpRealPowerCharacter (projection (𝒢 q)) s)
        Y.obj.representation)) :
    letI := (D N).topology
    P.obj.IsIrreducible :=
  IsKPInducedProduct.isIrreducible_of_jacquetMultiplicityOne_of_unitary_twist
    ((Nat.add_pos_right p hq).trans_eq h) hP
    (hcrit.pairMultiplicityOne_of_headAvoidance hp hq h hiX hiY havoid ω) s
    (pair_twist hp hq h s hadmX hadmY huX huY)

variable [NeZero n]

set_option maxHeartbeats 50000 in
private theorem exists_baseUnitaryTwist {r : ℕ}
    (ξ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (T : LocalSplitData (projection ξ)) (hn : (n : F) ≠ 0) (hr : 0 < r)
    (ρ : KPGenuineSmoothRep.{u, u} ξ T.topology ε)
    (hirr : letI := T.topology; ρ.obj.IsIrreducible) :
    letI := T.topology
    ∃ t : ℝ, Nonempty (UnitaryCentralCharacter (Langlands.twist
      (kpRealPowerCharacter (projection ξ) t) ρ.obj.representation)) := by
  let : TopologicalSpace ξ.Extension := T.topology
  let : IsTopologicalGroup ξ.Extension := T.isTopologicalGroup
  obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_irreducible_localCover ξ T ρ.obj hirr
  let : ρ.obj.representation.IsIrreducible := hirr
  let : Nontrivial ρ.obj := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ ξ.Extension) ρ.obj.representation.asModule
  have hχopen := SmoothRep.HasCentralCharacter.isOpen_ker (π := ρ.obj) hχ
  exact exists_kpRealPowerCharacter_unitaryCentralCharacter ξ T hr
    hn ρ.obj.representation χ hχopen hχ

omit [NeZero n] in
private theorem unitarizingExponent_eq (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {a b : ℤ} {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hmid : (Δ.interval a k hk).val.twiceMidpoint = (Δ.interval b l hl).val.twiceMidpoint)
    (t : ℝ) :
    (Δ.interval a k hk).val.headUnitarizingExponent t =
      (Δ.interval b l hl).val.headUnitarizingExponent t := by
  change 2 * a + (k : ℤ) - 1 = 2 * b + (l : ℤ) - 1 at hmid
  have hmidR : 2 * (a : ℝ) + (k : ℝ) - 1 = 2 * (b : ℝ) + (l : ℝ) - 1 := by
    exact_mod_cast hmid
  change t - Δ.val.exponent * ((a : ℝ) + ((k : ℝ) - 1) / 2) =
    t - Δ.val.exponent * ((b : ℝ) + ((l : ℝ) - 1) / 2)
  rw [show (a : ℝ) + ((k : ℝ) - 1) / 2 = (b : ℝ) + ((l : ℝ) - 1) / 2 by linarith]

private theorem member_ne_last_of_interval_end_lt
    (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {a b : ℤ} {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (hend : a + (k : ℤ) < b + (l : ℤ))
    {i : ℕ} (hi : i < k) :
    (Δ.interval a k hk).memberWeakClass i ≠ (Δ.interval b l hl).lastMemberWeakClass := by
  intro heq
  change (Δ.interval a k hk).memberWeakClass i =
    (Δ.interval b l hl).memberWeakClass (l - 1) at heq
  simp only [KPCuspidalSegment.memberWeakClass_eq_weakClassAt] at heq
  change Δ.weakClassAt (a + (i : ℤ)) = Δ.weakClassAt (b + ((l - 1 : ℕ) : ℤ)) at heq
  have hcoord := Δ.weakClassAt_injective heq
  omega

end Line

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
set_option maxHeartbeats 150000 in
/-- On one cuspidal line, the ordered product of two segment heads with the same midpoint
and strictly increasing final coordinates is irreducible. -/
theorem isIrreducible_centeredSegmentHeadPair
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    (Δ : KPCuspidalSegment.{u, u} hn hA K₀ H c D ε)
    {a b : ℤ} {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hmid : (Δ.interval a k hk).val.twiceMidpoint = (Δ.interval b l hl).val.twiceMidpoint)
    (hend : a + (k : ℤ) < b + (l : ℤ))
    {ωA : Subgroup.center (G₀ (Δ.interval a k hk).val.degree).Extension →* ℂˣ}
    {ωB : Subgroup.center (G₀ (Δ.interval b l hl).val.degree).Extension →* ℂˣ}
    {LA : 𝓡₀ (Δ.interval a k hk).val.degree} {LB : 𝓡₀ (Δ.interval b l hl).val.degree}
    (hLA : IsKPSegmentHead hn hA K₀ H c D ε (Δ.interval a k hk).val ωA LA)
    (hLB : IsKPSegmentHead hn hA K₀ H c D ε (Δ.interval b l hl).val ωB LB)
    {N : ℕ} (h : (Δ.interval a k hk).val.degree + (Δ.interval b l hl).val.degree = N)
    {ω : Subgroup.center (G₀ N).Extension →* ℂˣ} {P : 𝓡₀ N}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) (K := K₀) (H := H) (c := c) (D := D)
      (ε := ε) (Δ.interval a k hk).val.degree_pos (Δ.interval b l hl).val.degree_pos h LA LB ω P) :
    letI := (D N).topology
    P.obj.IsIrreducible := by
  let A := Δ.interval a k hk
  let B := Δ.interval b l hl
  obtain ⟨t, ⟨cbase⟩⟩ := exists_baseUnitaryTwist (ε := ε)
    (G₀ Δ.val.rank) (D Δ.val.rank) hn Δ.val.rank_pos Δ.val.base Δ.property.1.1
  have he := unitarizingExponent_eq (K := K₀) Δ hk hl hmid t
  have huA := IsKPSegmentHead.isUnitarizable_realPowerTwist hζ hH hψ A
    (ω := ωA) (L := LA) hLA t cbase
  have huB := IsKPSegmentHead.isUnitarizable_realPowerTwist hζ hH hψ B
    (ω := ωB) (L := LB) hLB t cbase
  have havoid : KPPairJacquetHeadAvoidance hn hA K₀ H c D ε LA LB := by
    refine ⟨B.lastMemberWeakClass, ?_, hLB.kpJacquetHeadContains_lastMemberWeakClass
      hζ H hH hn hA c hc ψ hψ D ε hfac B⟩
    intro S hS hv
    rw [hLA.isKPWeakCuspidalSupport_eq hζ H hH hn hA c hc ψ hψ D ε hfac A hS] at hv
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hv
    exact member_ne_last_of_interval_end_lt (K := K₀) Δ hk hl hend i.isLt hi
  let U (s : ℝ) : Prop :=
    letI := (D B.val.degree).topology
    IsUnitarizable (Langlands.twist (kpRealPowerCharacter (projection (G₀ B.val.degree)) s)
      LB.obj.representation)
  have huB' : U (A.val.headUnitarizingExponent t) :=
    Eq.mpr (congrArg U he) huB
  have hirrA := KPCuspidalSegment.head_isIrreducible A ωA LA hLA
  have hirrB := KPCuspidalSegment.head_isIrreducible B ωB LB hLB
  have hadmA := IsKPSegmentHead.isAdmissible A (ω := ωA) (L := LA) hLA
  have hadmB := IsKPSegmentHead.isAdmissible B (ω := ωB) (L := LB) hLB
  exact pair_irreducible (hn := hn) (hA := hA) (K := K₀) (H := H) (c := c) (D := D) (ε := ε)
    A.val.degree_pos B.val.degree_pos h (X := LA) (Y := LB) (ω := ω) (P := P) hP hcrit
    hirrA hirrB havoid (A.val.headUnitarizingExponent t) hadmA hadmB huA huB'

end Langlands.KazhdanPatterson
