import Langlands.Covering.KazhdanPatterson.KPMultisegmentUnlinkedReversal
import Langlands.Covering.KazhdanPatterson.KPProductHeadIrreducibility
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadSupport
import Langlands.Covering.KazhdanPatterson.KPWeakClassScalarValues
import Mathlib.Data.Fin.Tuple.Sort

/-! # Products of segment socles with distinct initial weak classes -/

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "SocleChoice" => KPCuspidalSegment.IsSocleRepresentation
  (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)

namespace KPMultisegmentOrdering

variable {r : ℕ}

/-- Reindex a segment enumeration by a permutation of its positions. -/
def permute (d : KPMultisegmentOrdering.{u, v} hn hA K H c D ε r)
    (p : Equiv.Perm (Fin d.length)) : KPMultisegmentOrdering.{u, v} hn hA K H c D ε r where
  length := d.length
  segments := d.segments ∘ p
  degree_sum := (Equiv.sum_comp p (fun i => (d.segments i).val.degree)).trans d.degree_sum

/-- Permuting an enumeration preserves its multiset of segments. -/
theorem sameSegments_permute (d : KPMultisegmentOrdering.{u, v} hn hA K H c D ε r)
    (p : Equiv.Perm (Fin d.length)) : d.multisegment.SameSegments (d.permute p).multisegment := by
  suffices h : d.multisegment = (d.permute p).multisegment by
    unfold KPMultisegment.SameSegments
    rw [h]
  exact Multiset.coe_eq_coe.mpr (p.ofFn_comp_perm d.segments).symm

variable {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
  {ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
  {P : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε}

/-- Pairwise weak unlinking is preserved by permuting the enumeration. -/
theorem IsPairwiseWeaklyUnlinked.permute (h : d.IsPairwiseWeaklyUnlinked)
    (p : Equiv.Perm (Fin d.length)) : (d.permute p).IsPairwiseWeaklyUnlinked :=
  fun i j hij => h (p i) (p j) (fun heq => hij (p.injective heq))

variable [NeZero n]

set_option maxHeartbeats 850000 in
/-- A product of pairwise weakly unlinked segments can be realized along any
permutation for the same central character. -/
theorem IsPairwiseWeaklyUnlinked.isProductOf_permute
    {R : KPSegmentRepresentationChoice hn hA K H c D ε}
    (hUn : d.IsPairwiseWeaklyUnlinked) (hP : d.IsProductOf R ω P)
    (p : Equiv.Perm (Fin d.length)) (hR : R.IsCoherent) (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K H c D ε) (hr : 0 < r) :
    (d.permute p).IsProductOf R ω P := by
  obtain ⟨hd, π, hπ, m, τ, hτ, ⟨e⟩⟩ := hP.exists_of_pos hr
  have hInd : IsKPInducedProduct hn hA K H c D ε d.shape hd π ω P := ⟨m, τ, hτ, ⟨e.symm⟩⟩
  obtain ⟨m₀, hm₀⟩ := hcalc.mapData r hr d.shape
  have hIrr (i : Fin d.length) := hR.isIrreducible _ _ (hπ i)
  obtain ⟨hgen, hscalar⟩ := hInd.blockScalar m₀ hm₀ hr hIrr hcalc.skew hcalc.radical (hcalc.torus r)
  obtain ⟨Q, hQ⟩ := hcalc.exists_isKPInducedProduct hr (d.permute p).shape hd
    (π := fun i => π (p i)) (fun i => hIrr (p i)) hgen (fun a =>
      (hscalar a).trans (Fintype.prod_equiv p.symm _ _ fun i =>
        congrArg (kpBlockScalar d.shape π a) (p.apply_symm_apply i).symm))
  obtain ⟨m', τ', hτ', ⟨e'⟩⟩ := hQ
  have hQ' : (d.permute p).IsProductOf R ω Q :=
    Or.inl ⟨hd, fun i => π (p i), fun i => hπ (p i), m', τ', hτ', ⟨e'.symm⟩⟩
  have hassoc : KPProductAssociativityProperty hn hA K H c D ε := by
    intro s C hC S hS φ hφ X hX mS ωS τS hτS mC hB mB ω₀ τC τB hτC hτB hXS
    exact (hcalc.assoc s C hC S hS φ hφ X hX mS ωS τS hτS mC hB mB ω₀ τC τB hτC hτB).2.2 hXS
  obtain ⟨ePQ⟩ := hP.nonempty_iso_of_sameSegments hR hassoc hcalc.oneBlockProduct hcomm hpair
    (fun hs B => hcalc.mapData _ hs B) hcalc.skew hcalc.radical hcalc.torus hlink hr
    hUn.isPrecedenceOrdered (hUn.permute p).isPrecedenceOrdered (d.sameSegments_permute p) hQ'
  exact Or.inl ⟨hd, fun i => π (p i), fun i => hπ (p i), m', τ', hτ', ⟨ePQ ≪≫ e'.symm⟩⟩

set_option maxHeartbeats 850000 in
/-- In increasing order of the initial scalar norms, distinct initial weak classes
give the head avoidance needed for irreducibility of a pairwise weakly unlinked
socle product. -/
private theorem IsSocleProduct.isIrreducible_of_monotone_firstMemberNorm
    (hP : d.IsSocleProduct ω P)
    (hUn : d.IsPairwiseWeaklyUnlinked)
    (hDistinct : Function.Injective (fun i => (d.segments i).memberWeakClass 0))
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    (hSorted : Monotone (fun i => segmentFirstMemberNorm a (d.segments i)))
    (hR : KPSegmentRepresentationChoice.IsCoherent SocleChoice)
    (hpair : KPSegmentRepresentationChoice.HasIrreducibleUnlinkedPairs SocleChoice)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hhead : KPSegmentHeadSupportFor hn hA K H c D ε)
    (hsupport : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hr : 0 < r) :
    letI := (D r).topology; P.obj.IsIrreducible := by
  have hProd := (d.isSocleProduct_iff_isProductOf ω P).mp hP
  obtain ⟨hd, π, hπ, m, τ, hτ, ⟨e⟩⟩ := hProd.exists_of_pos hr
  have hInd : IsKPInducedProduct hn hA K H c D ε d.shape hd π ω P := ⟨m, τ, hτ, ⟨e.symm⟩⟩
  have hRev := hUn.isKPInducedProduct_reverse hR hpair hcalc hcomm hlink hr hπ hInd
  have hIrr (i : Fin d.length) := hR.isIrreducible _ _ (hπ i)
  have hHeads (i : Fin d.length) :
      KPJacquetHeadContains hn hA K H c D ε (π i) ((d.segments i).memberWeakClass 0) := by
    obtain ⟨ωᵢ, hZ⟩ := hπ i
    refine ⟨fun S hS => hZ.member_zero_mem hfac (d.segments i) hS, ?_⟩
    intro b t hb ht h σ hσ σ₁ σ₂ h₁ h₂ m' ω' hτ' S hS
    exact hhead (d.segments i) ωᵢ (π i) hZ b t hb ht h σ σ₁ σ₂ m' ω' h₁ h₂ hσ hτ' S hS
  apply hInd.isIrreducible_of_reverse_of_diagonal hRev hcalc.criterion hsupport hIrr _ hr
  intro A hA'
  apply hA'.eq_zero_of_head_avoidance hIrr _ hHeads
  intro i j hji S hS hmem
  obtain ⟨_, hZ⟩ := hπ j
  rw [hZ.isKPWeakCuspidalSupport_eq hfac (d.segments j) hS] at hmem
  obtain ⟨l, _, hl⟩ := Multiset.mem_map.mp hmem
  change (d.segments j).memberWeakClass l = (d.segments i).memberWeakClass 0 at hl
  have hNorm := KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq hl a
  have hl0 : (l : ℕ) = 0 := by
    by_contra hne
    have hlt := (d.segments j).memberScalarNorm_strictAnti a ha (Nat.pos_of_ne_zero hne)
    have hle := hSorted hji.le
    change segmentFirstMemberNorm a (d.segments j) ≤ segmentFirstMemberNorm a (d.segments i) at hle
    unfold segmentFirstMemberNorm at hle
    exact (not_lt_of_ge hle) (hNorm ▸ hlt)
  rw [hl0] at hl
  exact hji.ne (hDistinct hl)

/-- A product of socle representations of pairwise weakly unlinked segments with
distinct initial weak classes is irreducible, given irreducibility for weakly
unlinked pairs. -/
theorem IsSocleProduct.isIrreducible_of_distinct_initial_classes
    (hP : d.IsSocleProduct ω P)
    (hUn : d.IsPairwiseWeaklyUnlinked)
    (hDistinct : Function.Injective (fun i => (d.segments i).memberWeakClass 0))
    (hR : KPSegmentRepresentationChoice.IsCoherent SocleChoice)
    (hpair : KPSegmentRepresentationChoice.HasIrreducibleUnlinkedPairs SocleChoice)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hhead : KPSegmentHeadSupportFor hn hA K H c D ε)
    (hsupport : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hr : 0 < r) :
    letI := (D r).topology; P.obj.IsIrreducible := by
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  let f (i : Fin d.length) := segmentFirstMemberNorm a (d.segments i)
  let p := Tuple.sort f
  have hProd := (d.isSocleProduct_iff_isProductOf ω P).mp hP
  have hPerm := hUn.isProductOf_permute hProd p hR hpair hcalc hcomm hlink hr
  have hSocle := ((d.permute p).isSocleProduct_iff_isProductOf ω P).mpr hPerm
  exact hSocle.isIrreducible_of_monotone_firstMemberNorm (hUn.permute p)
    (hDistinct.comp p.injective) a ha (Tuple.monotone_sort f) hR hpair hcalc hcomm hlink hfac
    hhead hsupport hr

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
