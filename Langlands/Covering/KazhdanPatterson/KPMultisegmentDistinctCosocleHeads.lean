import Langlands.Covering.KazhdanPatterson.KPMultisegmentDistinctSocleHeads
import Langlands.Covering.KazhdanPatterson.KPMultisegmentEndpointOrder
import Langlands.Covering.KazhdanPatterson.KPSegmentCosocleHeadSupport

/-! # Products of segment cosocles with distinct final weak classes -/

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

namespace KPMultisegmentOrdering

section FinalClasses

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

/-- No two positions of the enumeration carry segments with the same final weak class. -/
def HasDistinctFinalWeakClasses (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) : Prop :=
  Function.Injective (fun i => (d.segments i).lastMemberWeakClass)

end FinalClasses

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
  {r : ℕ}
  {d : KPMultisegmentOrdering.{u, u} hn hA
    (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε r}
  {ω : Subgroup.center
    ((steinbergKPCocycle (hc r) (ψ r) n hn hA H 0).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
  {P : KPGenuineSmoothRep.{u, u}
    ((steinbergKPCocycle (hc r) (ψ r) n hn hA H 0).pointwiseMul (determinantTwist H c))
    (D r).topology ε}

local notation "K₀" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "HeadChoice" => KPCuspidalSegment.IsHeadRepresentation
  (hn := hn) (hA := hA) (K := K₀) (H := H) (c := c) (D := D) (ε := ε)

include hH hψ in
/-- A decreasing order of final scalar norms gives head avoidance for segment
cosocles with distinct final weak classes. -/
private theorem IsCosocleProduct.isIrreducible_of_antitone_lastMemberNorm
    (hP : d.IsCosocleProduct ω P)
    (hUn : d.IsPairwiseWeaklyUnlinked)
    (hDistinct : d.HasDistinctFinalWeakClasses)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    (hSorted : Antitone (fun i => segmentLastMemberNorm a (d.segments i)))
    (hR : KPSegmentRepresentationChoice.IsCoherent HeadChoice)
    (hpair : KPSegmentRepresentationChoice.HasIrreducibleUnlinkedPairs HeadChoice)
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K₀ H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    (hsupport : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε)
    (hr : 0 < r) :
    letI := (D r).topology; P.obj.IsIrreducible := by
  have hProd := (d.isCosocleProduct_iff_isProductOf ω P).mp hP
  obtain ⟨hd, π, hπ, m, τ, hτ, ⟨e⟩⟩ := hProd.exists_of_pos hr
  have hInd : IsKPInducedProduct hn hA K₀ H c D ε d.shape hd π ω P := ⟨m, τ, hτ, ⟨e.symm⟩⟩
  have hRev := hUn.isKPInducedProduct_reverse hR hpair hcalc hcomm hlink hr hπ hInd
  have hIrr (i : Fin d.length) := hR.isIrreducible _ _ (hπ i)
  have hHeads (i : Fin d.length) :
      KPJacquetHeadContains hn hA K₀ H c D ε (π i) (d.segments i).lastMemberWeakClass := by
    obtain ⟨_, hL⟩ := hπ i
    exact hL.kpJacquetHeadContains_lastMemberWeakClass hζ H hH hn hA c hc ψ hψ D ε hfac
      (d.segments i)
  apply hInd.isIrreducible_of_reverse_of_diagonal hRev hcalc.criterion hsupport hIrr _ hr
  intro A hA'
  apply hA'.eq_zero_of_head_avoidance hIrr _ hHeads
  intro i j hji S hS hmem
  obtain ⟨_, hL⟩ := hπ j
  have hSupport := hL.isKPWeakCuspidalSupport_eq hζ H hH hn hA c hc ψ hψ D ε hfac
    (d.segments j) hS
  obtain ⟨l, _, hl⟩ := Multiset.mem_map.mp (hSupport ▸ hmem)
  change (d.segments j).memberWeakClass l =
    (d.segments i).memberWeakClass ((d.segments i).val.length - 1) at hl
  have hNorm := KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq hl a
  have hlLast : (l : ℕ) = (d.segments j).val.length - 1 := by
    have hlLength : (l : ℕ) < (d.segments j).val.length := l.isLt
    by_contra hne
    have hlLt : (l : ℕ) < (d.segments j).val.length - 1 := by omega
    have hStrict := (d.segments j).memberScalarNorm_strictAnti a ha hlLt
    have hLe := hSorted hji.le
    change segmentLastMemberNorm a (d.segments i) ≤ segmentLastMemberNorm a (d.segments j) at hLe
    exact (not_lt_of_ge hLe) (hStrict.trans_le hNorm.le)
  exact hji.ne (hDistinct ((congrArg (d.segments j).memberWeakClass hlLast).symm.trans hl))

include hH hψ in
/-- For the Hilbert-pairing Kazhdan–Patterson family, a positive-degree product of cosocles
of pairwise weakly unlinked segments with distinct final weak classes is irreducible,
given irreducibility for weakly unlinked pairs. -/
theorem IsCosocleProduct.isIrreducible_of_distinct_final_classes
    (hP : d.IsCosocleProduct ω P)
    (hUn : d.IsPairwiseWeaklyUnlinked)
    (hDistinct : d.HasDistinctFinalWeakClasses)
    (hR : KPSegmentRepresentationChoice.IsCoherent HeadChoice)
    (hpair : KPSegmentRepresentationChoice.HasIrreducibleUnlinkedPairs HeadChoice)
    (hcalc : KPProductCalculus hn hA K₀ H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K₀ H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K₀ H c D ε)
    (hfac : KPTensorFactorsFor hn hA K₀ H c D ε)
    (hsupport : KPJacquetInductionSupportCriterionFor hn hA K₀ H c D ε)
    (hr : 0 < r) :
    letI := (D r).topology; P.obj.IsIrreducible := by
  obtain ⟨a, ha⟩ := exists_scalar_abs_lt_one (F := F)
  let f (i : Fin d.length) := -segmentLastMemberNorm a (d.segments i)
  let p := Tuple.sort f
  have hProd := (d.isCosocleProduct_iff_isProductOf ω P).mp hP
  have hPerm := hUn.isProductOf_permute hProd p hR hpair hcalc hcomm hlink hr
  have hCosocle := ((d.permute p).isCosocleProduct_iff_isProductOf ω P).mpr hPerm
  have hDistinct' : (d.permute p).HasDistinctFinalWeakClasses := hDistinct.comp p.injective
  have hSorted : Antitone (fun i => segmentLastMemberNorm a ((d.permute p).segments i)) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort f hij)
  exact IsCosocleProduct.isIrreducible_of_antitone_lastMemberNorm hζ H hH hn hA c hc ψ hψ D ε
    hCosocle (hUn.permute p) hDistinct' a ha hSorted hR hpair hcalc hcomm hlink hfac hsupport hr

end Family

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
