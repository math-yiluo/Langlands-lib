import Langlands.Covering.KazhdanPatterson.KPCommonEndLadderScalarCut
import Langlands.Covering.KazhdanPatterson.KPCommonEndLadderTerminalJacquet
import Langlands.Covering.KazhdanPatterson.KPIrreducibleProductCommutationProof
import Langlands.Covering.KazhdanPatterson.KPJacquetInductionSupportCriterionProof
import Langlands.Covering.KazhdanPatterson.KPMultisegmentDistinctSocleHeads
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductIndependence
import Langlands.Covering.KazhdanPatterson.KPMultisegmentWordRecognition
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorJacquetLengthProof
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadSupport
import Langlands.Covering.KazhdanPatterson.KPTerminalBlockProduct

/-! # Irreducible products of the terminal class of a common-end ladder -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection
    ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

/-- Every common-end ladder with at least two rows supplies an irreducible
induced product of its terminal class, with one factor per row. -/
def HasKPCommonEndLadderTerminalProducts : Prop :=
  ∀ (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (b : ℤ) (k : ℕ), 1 < k →
    HasKPIrreducibleInducedProductOfWeakClass hn K H c D ε hA
      (k * Δ.val.rank) k (Δ.weakClassAt b)

variable {hn K H c D ε hA}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "𝓡" s:max => KPFamilyRep K H c ε D s

set_option maxHeartbeats 450000 in
private theorem socleProduct_has_cuspidalWord_support [NeZero n]
    (hcalc : KPProductCalculus hn hA K H c D ε)
    {r : ℕ} (hr : 0 < r) (L : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (P : 𝓡 r) (hP : L.IsSocleProduct ω P) :
    IsKPWeakCuspidalSupport hn hA K H c D ε P (L.cuspidalWord : Multiset _) := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  let C := L.shape.flatten L.cuspidalRefinement
  let I := BlockShape.leviRootSubsetEquiv r C
  have hI : kpRootShape r I = C := kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : I ⊆ BlockShape.leviRootSubsetEquiv r L.shape :=
    leviRootSubsetEquiv_flatten_subset L.shape L.cuspidalRefinement
  have hC : 0 < C.length := CuspidalSupport.length_pos_of_pos _ hr
  let m s hs (Q : BlockShape s) := (hcalc.mapData s hs Q).choose
  have hm s hs (Q : BlockShape s) := (hcalc.mapData s hs Q).choose_spec
  obtain ⟨X, hX, g, hg⟩ :=
    KPMultisegmentOrdering.exists_injective_kpLeviInduction_of_isSocleProduct
      hcalc.skew hcalc.radical hcalc.torus m hm hr L I hI hIJ hC ω P hP
  let k := kpWholeLeviEquiv (𝒢 r) (D r)
  let eInd := kpNormalizedInductionShapeIso (𝒢 r) (D r) hn ε I hI X
  let g' := g ≫ eInd.inv
  have hg' : Function.Injective (SmoothRep.hom g') :=
    (SmoothRep.hom_hom_injective eInd.symm).comp hg
  have hsub : P.obj.IsSubrepresentation ((kpNormalizedInduction (𝒢 r) (D r) hn ε C).obj X).obj :=
    ⟨(SmoothRep.pullbackSymmIso k P.obj).inv ≫ (SmoothRep.pullbackFunctor k.symm).map g' ≫
      (SmoothRep.pullbackSymmIso k _).hom,
      (SmoothRep.hom_hom_injective (SmoothRep.pullbackSymmIso k _)).comp
        ((show Function.Injective (SmoothRep.hom ((SmoothRep.pullbackFunctor k.symm).map g'))
          from hg').comp (SmoothRep.hom_hom_injective (SmoothRep.pullbackSymmIso k P.obj).symm))⟩
  have hSupp := isKPWeakCuspidalSupport_of_datum hn hA K H c D ε C hC P (m r hr C) ω
    L.cuspidalFactors L.cuspidalFamily_isIrreducible X hX
    (kpMetaplecticTensor_quasicuspidal (hτ := hX)
      (hFactors := L.cuspidalFamily_isKPQuasicuspidal)) hsub
  have hWord : kpWeakClassMultiset hn K H c D ε C L.cuspidalFactors
      L.cuspidalFamily_isIrreducible = (L.cuspidalWord : Multiset _) := by
    change (Multiset.map _ Finset.univ.val) = _
    rw [Fin.univ_val_map]
    rfl
  exact hWord ▸ hSupp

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
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "K₀" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "G₀" s:max => CentralTwoCocycle.pointwiseMul (K₀ s) (determinantTwist H c)
local notation "SocleChoice" => KPCuspidalSegment.IsSocleRepresentation
  (hn := hn) (hA := hA) (K := K₀) (H := H) (c := c) (D := D) (ε := ε)

set_option maxHeartbeats 700000 in
include hH hψ in
/-- In the Hilbert-pairing Steinberg family, irreducibility for weakly
unlinked pairs of segment socles yields the terminal-class products of the
common-end ladders. -/
theorem hasKPCommonEndLadderTerminalProducts_hilbertFamily
    (hpair : KPSegmentRepresentationChoice.HasIrreducibleUnlinkedPairs SocleChoice) :
    HasKPCommonEndLadderTerminalProducts hn K₀ H c D ε hA := by
  intro Δ b k hk
  let r := ∑ i : Fin k, (Δ.endingAt b i).val.degree
  let L : KPMultisegmentOrdering.{u, u} hn hA K₀ H c D ε r := Δ.commonEndLadder b k
  let B := L.shape
  let d := Δ.val.rank
  let x := Δ.weakClassAt b
  have hkpos : 0 < B.length := Nat.zero_lt_of_lt hk
  have hr : 0 < r := L.pos_of_length_pos hkpos
  let _ : TopologicalSpace (G₀ r).Extension := (D r).topology
  have hsize := Δ.rank_le_commonEndLadder_blockSize b k
  let S : BlockRefinement B := Δ.commonEndLadderTerminalRefinement b k
  have hpre : 0 < ∑ i, (B.size i - d) := by
    let i : Fin B.length := ⟨1, hk⟩
    have hsize₁ : B.size i = d + d := by
      change 2 * d = d + d
      exact two_mul d
    have hle : B.size i - d ≤ ∑ j, (B.size j - d) :=
      Finset.single_le_sum (f := fun j => B.size j - d) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _)
    rw [hsize₁, Nat.add_sub_cancel] at hle
    exact Δ.val.rank_pos.trans_le hle
  have hcalc := kpProductCalculus kpProductAssociativity kpOneBlockProduct
    F n hζ hn hA H hH c hc ψ hψ D ε
  have hR := isCoherent_isSocleRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hcomm := kpProductCommutationProperty_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
    kpIrreducibleProductCommutation
  have hUnique : KPReducibilityExponentUnique hn hA K₀ H c D ε := fun {s} =>
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε (r := s)
  have hfac : KPTensorFactorsFor hn hA K₀ H c D ε := fun {s} =>
    kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε (r := s)
  have hsupport := kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion
    F n hζ hn hA H hH c hc ψ hψ D ε
  have hhead := kpSegmentHeadSupportFor hζ H hH hn hA c hc ψ hψ D ε
  have hex := kpSegmentSocleExistsFor hζ H hH hn hA c hc ψ hψ D ε
  obtain ⟨ω, hω⟩ :=
    KPMultisegmentOrdering.exists_isCompatible_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hr L
  obtain ⟨P, hP⟩ :=
    KPMultisegmentOrdering.exists_socleProduct_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
      kpSegmentSocleHead hr L ω hω
  have hPirr := KPMultisegmentOrdering.IsSocleProduct.isIrreducible_of_distinct_initial_classes
    hP (Δ.commonEndLadder_isPairwiseWeaklyUnlinked hUnique b k)
      (Δ.commonEndLadder_initialWeakClass_injective b k) hR hpair hcalc hcomm
      (kpWeakLinkOrientation_of_unique hUnique) hfac hhead hsupport hr
  have hPword := socleProduct_has_cuspidalWord_support hcalc hr L ω P hP
  have hU : IsKPWeakCuspidalSupport hn hA K₀ H c D ε P
      (Multiset.replicate k x + (Δ.commonEndLadderPrefixWord b k : Multiset _)) :=
    Δ.commonEndLadder_word_multiset b k ▸ hPword
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  have hcut := Δ.commonEndLadder_hasScalarCut b k a ha
  have hcount : (Multiset.replicate k x).card = B.length := Multiset.card_replicate _ _
  obtain ⟨hB, π, hπ, m, τ, hτ, ⟨e⟩⟩ :=
    ((L.isSocleProduct_iff_isProductOf ω P).mp hP).exists_of_pos hr
  obtain ⟨m₀, hm₀⟩ := hcalc.mapData r hr B
  have hτ₀ := (isGenuineMetaplecticTensorProduct_iff_of_comparison
    B n (G₀ r) hn (D r) ε (fun i => K₀ (B.size i)) H c m m₀ hA
      (fun i => D (B.size i)) hB π ω τ).mp hτ
  have hπirr i := hR.isIrreducible (L.segments i) (π i) (hπ i)
  have hLength := kpMetaplecticTensorJacquetLength F n hζ hn hA H hH c hc ψ hψ D ε
    B hB S m₀ π ω τ hπirr hτ₀
  have hLast (i : Fin B.length) :
      (L.segments i).memberWeakClass ((L.segments i).val.length - 1) = x := by
    change (Δ.endingAt b i).memberWeakClass ((i : ℕ) + 1 - 1) = x
    rw [Nat.add_sub_cancel]
    exact Δ.endingAt_last_memberWeakClass b i
  let out := KPMultisegmentOrdering.exists_genuineTensor_terminalRefinementJacquet
    L d Δ.val.rank_pos hsize hcalc hfac hex hB (Δ.commonEndLadderTerminalRefinement_eq b k)
    x hLast m₀ hm₀ π hπ ω τ hτ₀ hLength
  let mS := out.choose
  let hS := out.choose_spec.choose
  let X := out.choose_spec.choose_spec.choose
  let α := out.choose_spec.choose_spec.choose_spec.choose
  let hα := out.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hCentral := out.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  let ωS := hCentral.choose
  have hX := hCentral.choose_spec.2
  have eP := (ObjectProperty.ι _).mapIso e.symm
  exact exists_irreducibleInducedProduct_terminalBlock hn K₀ H c D ε hA B d Δ.val.rank_pos hsize
    hcalc hr hB hpre τ P hPirr eP x a hU hcut hcount X hX.1.some mS hS α hα ωS hX.2.1 hX.2.2

end Family

end Langlands.KazhdanPatterson
