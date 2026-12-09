import Langlands.Covering.KazhdanPatterson.KPSegmentCosocleHeadSupport
import Langlands.Covering.KazhdanPatterson.KPSegmentReverseProductSocle

/-! # The irreducible socle of the forward product of preceding segment heads -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section WeakClasses

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- In precedence order, the last weak class of the second segment is absent from the first. -/
theorem KPCuspidalSegment.Precedes.memberWeakClass_ne_last
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {A B : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : A.Precedes B)
    {i : ℕ} (hi : i < A.val.length) :
    A.memberWeakClass i ≠ B.lastMemberWeakClass := by
  obtain ⟨_, E, a₂, l₂, hl₂, hE, hR, _, hend, _⟩ := h
  have hlenA := congrArg Set.ncard hE
  simp only [KPCuspidalSegment.support_ncard] at hlenA
  have hlenB := congrArg Set.ncard hR
  simp only [KPCuspidalSegment.support_ncard] at hlenB
  change l₂ = B.val.length at hlenB
  have hoffset := KPCuspidalSegment.memberWeakClass_ne_of_start_add_ne
    (Δ := E) (Δ' := E.interval a₂ l₂ hl₂) (i := i) (j := l₂ - 1) rfl rfl rfl (by
      change E.val.start + (i : ℤ) ≠ a₂ + ((l₂ - 1 : ℕ) : ℤ)
      omega)
  have hlast : (E.interval a₂ l₂ hl₂).memberWeakClass (l₂ - 1) = B.lastMemberWeakClass := by
    simpa only [KPCuspidalSegment.lastMemberWeakClass, ← hlenB] using
      KPCuspidalSegment.memberWeakClass_eq_of_support_eq hUnique hR (l₂ - 1)
  intro heq
  exact hoffset ((KPCuspidalSegment.memberWeakClass_eq_of_support_eq hUnique hE i).trans
    (heq.trans hlast.symm))

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

variable (hn hA K H c D ε) in
/-- The product of two segment heads in precedence order has an irreducible genuine socle. -/
def KPForwardSegmentHeadSocleFor : Prop :=
  ∀ {A B : KPCuspidalSegment.{u, u} hn hA K H c D ε}, A.Precedes B →
    ∀ {ωA : Subgroup.center (𝒢 A.val.degree).Extension →* ℂˣ}
      {ωB : Subgroup.center (𝒢 B.val.degree).Extension →* ℂˣ}
      {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree},
      IsKPSegmentHead hn hA K H c D ε A.val ωA LA →
      IsKPSegmentHead hn hA K H c D ε B.val ωB LB →
      ∀ {N : ℕ} (h : A.val.degree + B.val.degree = N)
        {ω : Subgroup.center (𝒢 N).Extension →* ℂˣ} {P : 𝓡 N},
        IsKPPairProduct (hn := hn) (hA := hA) A.val.degree_pos B.val.degree_pos h LA LB ω P →
        letI := (D N).topology
        ∃ S : 𝓡 N, Classification.IsIrreducibleSocle P.obj.representation S.obj.representation

end WeakClasses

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

local notation "K₀" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0

include hH hψ in
set_option maxHeartbeats 1000000 in
/-- For the Hilbert-pairing family, every product `L(A) × L(B)` with `A` preceding `B`
has an irreducible genuine socle. -/
theorem kpForwardSegmentHeadSocle
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K₀ H c D ε) :
    KPForwardSegmentHeadSocleFor hn hA K₀ H c D ε := by
  intro A B hpre ωA ωB LA LB hLA hLB N h ω P hP
  have havoid : KPPairJacquetHeadAvoidance hn hA K₀ H c D ε LA LB := by
    refine ⟨B.lastMemberWeakClass, ?_, hLB.kpJacquetHeadContains_lastMemberWeakClass
      hζ H hH hn hA c hc ψ hψ D ε hfac B⟩
    intro T hT hv
    rw [hLA.isKPWeakCuspidalSupport_eq hζ H hH hn hA c hc ψ hψ D ε hfac A hT] at hv
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hv
    exact hpre.memberWeakClass_ne_last hUnique i.isLt hi
  have hN := (Nat.add_pos_right A.val.degree B.val.degree_pos).trans_eq h
  exact IsKPInducedProduct.exists_isIrreducibleSocle_of_jacquetMultiplicityOne hP hN
    (hcrit.pairMultiplicityOne_of_headAvoidance A.val.degree_pos B.val.degree_pos h
      hLA.choose_spec.choose_spec.2.1 hLB.choose_spec.choose_spec.2.1 havoid ω)

end Family

end Langlands.KazhdanPatterson
