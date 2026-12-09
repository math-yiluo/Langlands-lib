import Langlands.Covering.KazhdanPatterson.KPCommonEndLadderProduct
import Langlands.Covering.KazhdanPatterson.KPUnlinkedProductReduction
import Langlands.Representation.Classification.SegmentHeadSupportStep
import Langlands.Representation.Classification.SegmentSocleProductData

/-! # Products of singleton segments in a common weak class -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Classification
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection
    ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "𝓡" s:max => KPFamilyRep K H c ε D s
local notation "SocleChoice" => KPCuspidalSegment.IsSocleRepresentation
  (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
local notation "HeadChoice" => KPCuspidalSegment.IsHeadRepresentation
  (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)

/-- On each singleton segment, the chosen representation is irreducible
and belongs to the weak class of its sole cuspidal member. -/
def KPSegmentRepresentationChoice.HasSingletonMemberClass
    (R : KPSegmentRepresentationChoice hn hA K H c D ε) : Prop :=
  ∀ (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (X : 𝓡 Δ.val.degree), R Δ X →
    Δ.val.length = 1 →
    ∃ hX : (letI := (D Δ.val.degree).topology; X.obj.IsIrreducible),
      kpWeakClassOf hn K H c D ε X hX = Δ.memberWeakClass 0

variable [NeZero n]

set_option maxHeartbeats 150000 in
/-- The weak class of a singleton segment socle is the class of its member. -/
theorem KPProductCalculus.socleChoice_hasSingletonMemberClass
    (hcalc : KPProductCalculus hn hA K H c D ε) :
    KPSegmentRepresentationChoice.HasSingletonMemberClass SocleChoice := by
  intro Δ X hX h
  obtain ⟨ω, hZ⟩ := hX
  have hIrr := KPCuspidalSegment.socle_isIrreducible Δ ω X hZ
  have hMember := Δ.val.member_isIrreducible 0 Δ.property.1.1
  have hr := Δ.rank_eq_degree_of_length_eq_one h
  have hCast := rankCastRep_isIrreducible K H c ε D hr _ hMember
  have hWeak := hcalc.isKPWeaklyEquivalent_of_segmentSocle_of_length_eq_one Δ h hZ
  have hClass := (kpWeakClassOf_eq_iff hCast hIrr).mpr hWeak
  exact ⟨hIrr, hClass.symm.trans (kpWeakClassOf_rankCastRep hr hMember hCast)⟩

private theorem head_isSocle_of_irreducible
    {G : Type u} [Group G] {V W : Type u}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {π : Representation ℂ G W}
    (hHead : IsIrreducibleHead ρ π) (hρ : ρ.IsIrreducible) :
    IsIrreducibleSocle ρ π := by
  obtain ⟨e⟩ := IsIrreducibleHead.nonempty_equiv_of_quotient hHead hρ
    (Representation.IntertwiningMap.id ρ) Function.surjective_id
  exact IsIrreducibleSubrepresentation.isIrreducibleSocle_of_irreducible
    ⟨hHead.1, e.symm.toIntertwiningMap, e.symm.injective⟩ hρ

omit [NeZero n] in
set_option maxHeartbeats 60000 in
private theorem segmentSocle_of_head_of_length_eq_one
    (Δ : KPSegment.{u, u, u} (fun s => 𝒢 s) D ε) (h : Δ.length = 1)
    {ω : Subgroup.center (𝒢 Δ.degree).Extension →* ℂˣ} {X : 𝓡 Δ.degree}
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω X) :
    IsKPSegmentSocle hn hA K H c D ε Δ ω X := by
  let := (D Δ.degree).topology
  obtain ⟨m, τ, hτ, hHead⟩ := hL
  refine ⟨m, τ, hτ, head_isSocle_of_irreducible hHead ?_⟩
  exact IsKPInducedProduct.isIrreducible_of_length_eq_one
    (IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct hτ) h

set_option maxHeartbeats 60000 in
/-- The normalized induction for a singleton segment is irreducible, so its
head is also its socle and has the weak class of the member. -/
theorem KPProductCalculus.headChoice_hasSingletonMemberClass
    (hcalc : KPProductCalculus hn hA K H c D ε) :
    KPSegmentRepresentationChoice.HasSingletonMemberClass HeadChoice := by
  intro Δ X hX h
  obtain ⟨ω, hL⟩ := hX
  have hZ := segmentSocle_of_head_of_length_eq_one Δ.val h hL
  exact KPProductCalculus.socleChoice_hasSingletonMemberClass hcalc Δ X ⟨ω, hZ⟩ h

set_option maxHeartbeats 350000 in
/-- The ladder witness transfers to any product of singleton segments whose
chosen factors have the same weak class as the singleton members. -/
theorem HasKPCommonEndLadderTerminalProducts.hasIrreducibleSingletonClassProducts
    (hLadder : HasKPCommonEndLadderTerminalProducts hn K H c D ε hA)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {R : KPSegmentRepresentationChoice hn hA K H c D ε} (hR : R.HasSingletonMemberClass) :
    R.HasIrreducibleSingletonClassProducts := by
  intro r L χ ω P hOnly hP
  by_cases hk : L.length ≤ 1
  · exact hP.isIrreducible_of_length_le_one hk
  have hk' : 1 < L.length := Nat.lt_of_not_ge hk
  have hB := Nat.zero_lt_of_lt hk'
  have hr := L.pos_of_length_pos hB
  let i₀ : Fin L.length := ⟨0, hB⟩
  let Δ := L.segments i₀
  have hAt : Δ.memberWeakClass 0 = Δ.weakClassAt Δ.val.start := by
    simpa only [Nat.cast_zero, add_zero] using Δ.memberWeakClass_eq_weakClassAt 0
  have hχ : Δ.weakClassAt Δ.val.start = χ := hAt.symm.trans (hOnly i₀).2
  have hsize (i : Fin L.length) : L.shape.size i = Δ.val.rank :=
    ((L.segments i).rank_eq_degree_of_length_eq_one (hOnly i).1).symm.trans
      (congrArg Sigma.fst ((hOnly i).2.trans (hOnly i₀).2.symm))
  have hRank : L.length * Δ.val.rank = r := by
    have hsum := L.shape.sum_eq
    change (∑ i : Fin L.length, L.shape.size i) = r at hsum
    simp only [hsize, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    exact hsum
  have hW : HasKPIrreducibleInducedProductOfWeakClass hn K H c D ε hA r L.length χ :=
    Eq.mp (congrArg₂ (fun s y =>
      HasKPIrreducibleInducedProductOfWeakClass hn K H c D ε hA s L.length y) hRank hχ)
      (hLadder Δ Δ.val.start L.length hk')
  obtain ⟨hB', π, hπ, m, τ, hτ, ⟨e⟩⟩ := hP.exists_of_pos hr
  let p (i : Fin L.length) := hR (L.segments i) (π i) (hπ i) (hOnly i).1
  let hπIrr (i : Fin L.length) := (p i).choose
  have hπClass (i : Fin L.length) := (p i).choose_spec.trans (hOnly i).2
  have hProd : IsKPInducedProduct hn hA K H c D ε L.shape hB' π ω P := ⟨m, τ, hτ, ⟨e.symm⟩⟩
  exact hW.isIrreducible hr hcalc hB' hπIrr rfl hπClass hProd

set_option maxHeartbeats 300000 in
/-- The two-segment theorem implies irreducibility for all products of socles
or cosocles of singleton segments in a common weak class. -/
theorem kpSingletonClassProductIrreducibility_of_twoSegment
    (hTwo : KPTwoSegmentProductStatement.{u}) : KPSingletonClassProductIrreducibilityStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ
  dsimp only
  intro D ε
  have hcalc := kpProductCalculus kpProductAssociativity kpOneBlockProduct
    F n hζ hn hA H hH c hc ψ hψ D ε
  have hpair := hasIrreducibleUnlinkedPairs_socle_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hTwo
  have hLadder := hasKPCommonEndLadderTerminalProducts_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hpair
  exact ⟨hLadder.hasIrreducibleSingletonClassProducts hcalc hcalc.socleChoice_hasSingletonMemberClass,
    hLadder.hasIrreducibleSingletonClassProducts hcalc hcalc.headChoice_hasSingletonMemberClass⟩

/-- Irreducibility of all pairwise weakly unlinked products follows from the
two-segment theorem. -/
theorem kpUnlinkedProductIrreducibility_of_twoSegment
    (hTwo : KPTwoSegmentProductStatement.{u}) : KPUnlinkedProductIrreducibilityStatement.{u} :=
  kpUnlinkedProductIrreducibility_of_twoSegment_and_singletonClass hTwo
    (kpSingletonClassProductIrreducibility_of_twoSegment hTwo)

end Langlands.KazhdanPatterson
