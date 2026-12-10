import Langlands.Covering.KazhdanPatterson.KPMultisegmentHeadJacquetWords
import Langlands.Covering.KazhdanPatterson.KPSegmentPairUniformJacquet

/-! # Uniform Jacquet lengths of products of segment heads -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (projection)
open Classification.SegmentSocleJacquetReduction

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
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

set_option maxHeartbeats 60000 in
set_option backward.isDefEq.respectTransparency false in
/-- One segment head has uniform Jacquet length one. -/
theorem IsKPSegmentHead.kpJacquetLength_eq_one
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
    {A : Seg} {C : BlockShape A.val.degree} (hC : ∀ i, C.size i = A.val.rank)
    {ω : Char A.val.degree} {L : 𝓡 A.val.degree}
    (hL : IsKPSegmentHead hn hA K H c D ε A.val ω L) :
    kpJacquetLength (𝒢 A.val.degree) (D A.val.degree) hn ε C L = 1 := by
  let _ : TopologicalSpace (𝒢 A.val.degree).Extension := (D A.val.degree).topology
  have hc : C = A.val.shape :=
    blockShape_eq_of_size_eq A.val.rank_pos C A.val.shape hC (fun _ => rfl)
  have hTensor := KPCuspidalSegment.isGenuineMetaplecticTensorProduct_headJacquet
    hrev hcalc.skew hcalc.radical hcalc.torus (fun k hk S => (hcalc.mapData k hk S).choose)
    A ω L hL (hcalc.mapData A.val.degree A.val.degree_pos A.val.shape).choose
  have hIrr : ((kpNormalizedJacquet (𝒢 A.val.degree) (D A.val.degree) hn ε A.val.shape).obj
      L).obj.IsIrreducible := hTensor.1
  have hOne := repLength_eq_one_iff.mpr hIrr
  subst C
  beta_reduce at hOne ⊢
  exact hOne

set_option maxHeartbeats 20000 in
set_option maxRecDepth 300 in
/-- The uniform Jacquet length of a multisegment product of heads counts
whole-target-block representatives when the cuspidal rank is uniform. -/
theorem KPMultisegmentOrdering.repLength_uniformJacquet_of_isCosocleProduct
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
    (hLength : KPMetaplecticTensorJacquetLengthFor hn hA K H c D ε)
    {r q : ℕ} (hr : 0 < r) (hq : 0 < q)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (hd : 0 < d.length)
    (hRank : ∀ i, (d.segments i).val.rank = q)
    {ω : Char r} {P : 𝓡 r} (hP : d.IsCosocleProduct ω P) :
    kpJacquetLength (𝒢 r) (D r) hn ε d.cuspidalShape P =
      (Nat.card (KPWholeTargetRepresentatives (BlockShape.leviRootSubsetEquiv r d.cuspidalShape)
        (BlockShape.leviRootSubsetEquiv r d.shape) Finset.univ) : ℕ∞) := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  obtain ⟨hl, π, hπ, m, τ, hτ, ⟨eP⟩⟩ | ⟨h0, -⟩ := hP
  swap
  · exact (hd.ne' h0).elim
  let m₀ := fun k hk S => (hcalc.mapData k hk S).choose
  have hm₀ : ∀ k (hk : 0 < k) S g, (m₀ k hk S).cochain g = 1 :=
    fun k hk S => (hcalc.mapData k hk S).choose_spec
  have hτ' := (isGenuineMetaplecticTensorProduct_iff_of_comparison (e := n) (he := hn)
    (hexp := hA) (hB := hl) (m := m) (m' := m₀ r hr d.shape) (π := π) (ω := ω)
    (τ := τ)).mp hτ
  have hQ (i : Fin d.shape.length) : 0 < (d.cuspidalRefinement i).length :=
    (d.segments i).val.length_pos
  have hC : 0 < (d.shape.flatten d.cuspidalRefinement).length := d.cuspidalShape_length_pos hd
  choose ωᵢ hωᵢ using hπ
  have hπi (i : Fin d.shape.length) : letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible :=
    (hωᵢ i).choose_spec.choose_spec.2.1
  have hInner (i : Fin d.shape.length) :
      IsGenuineMetaplecticTensorProduct (d.cuspidalRefinement i) n
        (𝒢 (d.shape.size i)) hn (D (d.shape.size i)) ε
        (fun j => K ((d.cuspidalRefinement i).size j)) H c
        (m₀ _ (d.shape.positive i) (d.cuspidalRefinement i)) hA
        (fun j => D ((d.cuspidalRefinement i).size j)) (hQ i)
        (nestedRankRep d.shape d.cuspidalRefinement K H c ε D d.cuspidalFactorsDown i) (ωᵢ i)
        (letI := (D (d.shape.size i)).topology
         (kpNormalizedJacquet (𝒢 (d.shape.size i)) (D (d.shape.size i)) hn ε
           (d.cuspidalRefinement i)).obj (π i)) := by
    rw [d.nestedRankRep_cuspidalFamilyDown i]
    exact KPCuspidalSegment.isGenuineMetaplecticTensorProduct_headJacquet
      hrev hcalc.skew hcalc.radical hcalc.torus m₀ (d.segments i) (ωᵢ i) (π i) (hωᵢ i)
      (m₀ _ (d.shape.positive i) (d.cuspidalRefinement i))
  let Q := d.cuspidalRefinement
  have hRange := KPRefinementCuspidalRange.of_tensor (hn := hn) (hA := hA)
    (B := d.shape) (S := Q) hl hQ hC (hm₀ r hr d.shape)
    (fun i => hm₀ _ (d.shape.positive i) (Q i)) (hm₀ r hr _)
    hπi hτ' (α := d.cuspidalFactorsDown) d.cuspidalFamilyDown_isKPQuasicuspidal ωᵢ hInner
  have hR : ((refinedCoveredFineJacquetFunctor d.shape Q (𝒢 r) (D r) hn).obj τ.obj).IsIrreducible := by
    apply repLength_eq_one_iff.mp
    refine (hLength d.shape hl Q _ π ω τ hπi hτ').trans ?_
    exact Finset.prod_eq_one fun i _ => repLength_eq_one_iff.mpr (hInner i).1
  have hCu (i : Fin (d.shape.flatten Q).length) : (d.shape.flatten Q).size i = q :=
    hRank (d.cuspidalIndex i).1
  have hCount := hRange.repLength_uniformJacquet_induction (𝒢 r) (D r) hn ε hq hCu τ hR
  let J := kpNormalizedJacquet (𝒢 r) (D r) hn ε d.cuspidalShape
  let eJ := (ObjectProperty.ι _).mapIso (J.mapIso eP)
  have hIso := repLength_congr (SmoothRep.equivOfIso eJ)
  beta_reduce at hIso hCount ⊢
  exact hIso.trans hCount

private theorem headPair_family_heq {r : ℕ} {C E : BlockShape r} (h : C = E)
    {π : ∀ i : Fin C.length, 𝓡 (C.size i)} {π' : ∀ i : Fin E.length, 𝓡 (E.size i)}
    (hπ : ∀ i, HEq (π i) (π' (Fin.cast (congrArg BlockShape.length h) i))) :
    HEq π π' := by
  subst h
  exact heq_of_eq (funext fun i => eq_of_heq (hπ i))

namespace KPMultisegmentOrdering

/-- The two factors on the block shape of the ordering `ofPair A B h`. -/
def ofPairFactors {T : ℕ → Type v} {A B : Seg} {r : ℕ}
    (h : A.val.degree + B.val.degree = r) (a : T A.val.degree) (b : T B.val.degree) :
    ∀ i : Fin (ofPair A B h).shape.length, T ((ofPair A B h).shape.size i) :=
  Fin.cons a (Fin.cons b finZeroElim)

set_option maxHeartbeats 45000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two-factor normalized induction of segment heads realizes the corresponding ordering. -/
theorem ofPair_isCosocleProduct {A B : Seg} {r : ℕ} {h : A.val.degree + B.val.degree = r}
    {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree}
    {ωA : Char A.val.degree} {ωB : Char B.val.degree}
    {ω : Char r} {P : 𝓡 r}
    (hLA : IsKPSegmentHead hn hA K H c D ε A.val ωA LA)
    (hLB : IsKPSegmentHead hn hA K H c D ε B.val ωB LB)
    (hP : IsKPPairProduct (hn := hn) (hA := hA) A.val.degree_pos B.val.degree_pos h LA LB ω P) :
    (ofPair A B h).IsCosocleProduct ω P := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let π := blockPairFamily (T := fun t => 𝓡 t) A.val.degree_pos B.val.degree_pos h LA LB
  let π' := ofPairFactors (T := fun t => 𝓡 t) (A := A) (B := B) h LA LB
  have heπ : HEq π π' := by
    apply headPair_family_heq (ofPair_shape A B h).symm
    intro i
    change Fin 2 at i
    fin_cases i <;> rfl
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP.of_shape_eq (ofPair_shape A B h).symm Nat.zero_lt_two heπ
  refine Or.inl ⟨Nat.zero_lt_two, π', ?_, m, τ, hτ, ⟨e.symm⟩⟩
  intro i
  change Fin 2 at i
  fin_cases i
  · exact ⟨ωA, hLA⟩
  · exact ⟨ωB, hLB⟩

end KPMultisegmentOrdering

private theorem size_at_two_block_index {r : ℕ} {B C : BlockShape r} (h : B = C)
    (hB : B.length = 2) (hC : C.length = 2) (i : Fin 2) :
    B.size (Fin.cast hB.symm i) = C.size (Fin.cast hC.symm i) := by
  cases h
  rfl

private theorem card_wholeTargets_of_uniform_pair {r a b q : ℕ} (hq : 0 < q)
    (hr : r = (a + b) * q) (E B : BlockShape r) (hE : ∀ i, E.size i = q)
    (hB : B.length = 2) (h₀ : B.size (Fin.cast hB.symm 0) = a * q)
    (h₁ : B.size (Fin.cast hB.symm 1) = b * q) :
    Nat.card (KPWholeTargetRepresentatives (BlockShape.leviRootSubsetEquiv r E)
      (BlockShape.leviRootSubsetEquiv r B) Finset.univ) = (a + b).choose a := by
  subst r
  let I := BlockShape.leviRootSubsetEquiv ((a + b) * q) E
  let J := BlockShape.leviRootSubsetEquiv ((a + b) * q) B
  have hI : kpRootShape _ I = BlockShape.uniform (a + b) q hq :=
    (kpRootShape_leviRootSubsetEquiv _ _).trans (eq_uniform_of_size_eq hq _ hE)
  have hJ : kpRootShape _ J = B := kpRootShape_leviRootSubsetEquiv _ _
  have hJ₂ : (kpRootShape _ J).length = 2 := (congrArg BlockShape.length hJ).trans hB
  have hJ₀ := (size_at_two_block_index hJ hJ₂ hB 0).trans h₀
  have hJ₁ := (size_at_two_block_index hJ hJ₂ hB 1).trans h₁
  exact card_kpWholeTargetRepresentatives_two_blocks hq hI hJ₂ hJ₀ hJ₁

set_option maxHeartbeats 45000 in
set_option backward.isDefEq.respectTransparency false in
/-- A product of two segment heads of common cuspidal rank has binomial Jacquet length on
any uniform shape of that rank. -/
theorem IsKPPairProduct.kpJacquetLength_eq_choose_of_segmentHeads
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hrev : KPHeadIsReversedSocle hn hA K H c D ε)
    (hLength : KPMetaplecticTensorJacquetLengthFor hn hA K H c D ε)
    {A B : Seg} {r q : ℕ} (hq : 0 < q) (hAq : A.val.rank = q) (hBq : B.val.rank = q)
    {h : A.val.degree + B.val.degree = r} {C : BlockShape r} (hC : ∀ i, C.size i = q)
    {LA : 𝓡 A.val.degree} {LB : 𝓡 B.val.degree}
    {ωA : Char A.val.degree} {ωB : Char B.val.degree}
    {ω : Char r} {P : 𝓡 r}
    (hLA : IsKPSegmentHead hn hA K H c D ε A.val ωA LA)
    (hLB : IsKPSegmentHead hn hA K H c D ε B.val ωB LB)
    (hP : IsKPPairProduct (hn := hn) (hA := hA) A.val.degree_pos B.val.degree_pos h LA LB ω P) :
    kpJacquetLength (𝒢 r) (D r) hn ε C P =
      ((A.val.length + B.val.length).choose A.val.length : ℕ∞) := by
  have h₀ : A.val.degree = A.val.length * q := congrArg (A.val.length * ·) hAq
  have h₁ : B.val.degree = B.val.length * q := congrArg (B.val.length * ·) hBq
  have hdeg : r = (A.val.length + B.val.length) * q :=
    h.symm.trans ((congrArg₂ Nat.add h₀ h₁).trans (Nat.add_mul _ _ _).symm)
  let d := KPMultisegmentOrdering.ofPair A B h
  have hRank (i : Fin d.length) : (d.segments i).val.rank = q := by
    change Fin 2 at i
    fin_cases i
    · exact hAq
    · exact hBq
  have hE (i : Fin d.cuspidalShape.length) : d.cuspidalShape.size i = q :=
    hRank (d.cuspidalIndex i).1
  have hshape : C = d.cuspidalShape := blockShape_eq_of_size_eq hq _ _ hC hE
  have hc := card_wholeTargets_of_uniform_pair hq hdeg d.cuspidalShape d.shape hE rfl h₀ h₁
  have hr : 0 < r := h ▸ Nat.add_pos_left A.val.degree_pos B.val.degree
  have hd : d.IsCosocleProduct ω P := KPMultisegmentOrdering.ofPair_isCosocleProduct hLA hLB hP
  have hCount := d.repLength_uniformJacquet_of_isCosocleProduct hcalc hrev hLength hr hq
    Nat.zero_lt_two hRank hd
  subst C
  beta_reduce at hCount ⊢
  exact hCount.trans (congrArg (fun k : ℕ => (k : ℕ∞)) hc)

end Langlands.KazhdanPatterson
