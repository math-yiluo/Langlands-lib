import Langlands.Covering.KazhdanPatterson.KPInducingSegmentLength
import Langlands.Covering.KazhdanPatterson.KPInducingSegmentEmbedding
import Langlands.Covering.KazhdanPatterson.KPEssentiallySquareIntegrableSegmentHeadStatement
import Langlands.Covering.KazhdanPatterson.KPMultisegmentClassificationProof
import Langlands.Covering.KazhdanPatterson.KPComparisonCenteredTensor
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCosocleExchange
import Langlands.Covering.KazhdanPatterson.KPMultisegmentFixedOrdering
import Langlands.Covering.KazhdanPatterson.KPWeakClassContragredient
import Langlands.Covering.KazhdanPatterson.KPSegmentContragredientProof
import Langlands.Covering.KazhdanPatterson.KPOneBlockProductProof
import Langlands.Covering.KazhdanPatterson.KPSegmentSocleHeadProof
import Langlands.Representation.Category.SubquotientLengthTwo
import Langlands.Representation.Smooth.IrreducibleRealization

/-! # Realization of essentially square-integrable representations by segment heads -/

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory MeasureTheory InducingScalar
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

section Singleton

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

local notation "Kₕ" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
local notation "Gₕ" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (Kₕ s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

set_option maxHeartbeats 500000 in
include hH hψ in
private theorem segmentHead_of_singleton {r : ℕ}
    (d : KPMultisegmentOrdering.{0,0} hn hA Kₕ H c D ε r) (hd : d.length = 1)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (P X : KPGenuineSmoothRep.{0,0} (Gₕ r) (D r).topology ε)
    (hP : d.IsCosocleProduct ω P) :
    letI := (D r).topology
    X.obj.IsIrreducible → X.obj.IsSubrepresentation P.obj →
    ∃ (Δ : KPCuspidalSegment.{0,0} hn hA Kₕ H c D ε)
      (ω : Subgroup.center (Gₕ Δ.val.degree).Extension →* ℂˣ)
      (Z : KPGenuineSmoothRep.{0,0} (Gₕ Δ.val.degree) (D Δ.val.degree).topology ε),
      IsKPSegmentHead hn hA Kₕ H c D ε Δ.val ω Z ∧
        (⟨Δ.val.degree, (letI := (D Δ.val.degree).topology; Z.obj.isoClass)⟩ :
          Σ s : ℕ, letI := (D s).topology; SmoothRep.IsoClass.{0,0,0} ℂ (Gₕ s).Extension) =
          ⟨r, X.obj.isoClass⟩ := by
  have hl : (List.ofFn d.segments).length = 1 := List.length_ofFn.trans hd
  note_term hlist := List.length_eq_one_iff.mp hl
  refine Exists.elim hlist ?_
  intro Δ hΔ
  have he : Δ.val.degree = r := by
    simpa only [KPMultisegmentOrdering.multisegment, hΔ, KPMultisegment.degree_coe,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using d.multisegment_degree
  subst r
  let r := Δ.val.degree
  let : TopologicalSpace (Gₕ r).Extension := (D r).topology
  intro hirr hsub
  have hcmp {s : ℕ} (hs : 0 < s) (B : BlockShape s) :=
    kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs B
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  note_term hω := KPMultisegmentOrdering.IsCosocleProduct.isCompatible
    (K := Kₕ) (D := D) (ε := ε) (hn := hn) (hA := hA)
    hcmp hskew hrad htorus Δ.val.degree_pos hP
  note_term hz := KPMultisegmentOrdering.exists_singletonCosocle_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε kpSegmentSocleHead kpOneBlockProduct Δ rfl d hΔ ω hω
  let Z := hz.choose
  note_term hZ := hz.choose_spec.1
  note_term hZP := hz.choose_spec.2
  have hZ' : IsKPSegmentHead hn hA Kₕ H c D ε Δ.val ω Z := by exact_conv hZ
  have hZP' : d.IsCosocleProduct ω Z := by exact_conv hZP
  note_term hiso := KPMultisegmentOrdering.IsCosocleProduct.nonempty_iso
    (K := Kₕ) (D := D) (ε := ε) (hn := hn) (hA := hA) (d := d)
    hskew hrad htorus Δ.val.degree_pos hZP' hP
  let e := Classical.choice hiso
  let e' := (ObjectProperty.ι _).mapIso e
  have hPi := SmoothRep.isIrreducible_of_iso e' (Δ.head_isIrreducible ω Z hZ')
  note_term hi := SmoothRep.nonempty_iso_of_isSubquotient_of_isIrreducible hPi hirr hsub.isSubquotient
  let i := Classical.choice hi
  refine ⟨Δ, ω, Z, hZ', ?_⟩
  have hziso := (SmoothRep.isoClass_eq_iff Z.obj X.obj).mpr ⟨e' ≪≫ i.symm⟩
  exact congrArg (fun z => (⟨r, z⟩ : Σ s : ℕ, letI := (D s).topology;
    SmoothRep.IsoClass.{0,0,0} ℂ (Gₕ s).Extension)) hziso

end Singleton

set_option maxHeartbeats 500000 in
/-- The segment realization in Zou, Proposition 3.16, for positive rank. -/
theorem kpEssentiallySquareIntegrableSegmentHead : KPEssentiallySquareIntegrableSegmentHeadStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r hr X hX
  let : TopologicalSpace (G r).Extension := (D r).topology
  let : IsTopologicalGroup (G r).Extension := (D r).isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace (G r).Extension := (D r).locallyCompactSpace
  let Q := (G r).Extension ⧸ Subgroup.center (G r).Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  obtain ⟨hirr, hsq⟩ := hX
  let μ : Measure Q := Measure.haar
  let : μ.IsHaarMeasure := by unfold μ; infer_instance
  note_term hex := hsq μ
  let χ := Exists.choose hex
  let hχ := Exists.choose (Exists.choose_spec hex)
  note_term hs := Exists.choose_spec (Exists.choose_spec hex)
  let a := (LocalFieldData.ofInstances F).uniformizerUnit
  have ha := residueNormalizedAbsoluteValue_uniformizerUnit_lt_one (F := F)
  have hval : ValuativeRel.valuation F (a : F) < 1 := by
    let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
    have hπ : e (ValuativeRel.valuation F (a : F)) = WithZero.exp (-1) :=
      (LocalFieldData.ofInstances F).discreteValuation_uniformizer
    rw [← e.strictMono.lt_iff_lt, hπ, map_one, WithZero.exp_lt_one_iff]
    norm_num
  note_term htw := exists_twist_factor (G r) hn hr χ a
  let t := htw.choose
  note_term ht := htw.choose_spec.1
  note_term ht₀ := htw.choose_spec.2.1
  note_term ht₁ := htw.choose_spec.2.2
  have hε : ε.inverse.inverse = ε := Subtype.ext (inv_inv ε.val)
  have hclass := (kpMultisegmentClassification F n hζ hn hA H hH c hc ψ hψ D ε.inverse).2 r
  have hu : KPReducibilityExponentUnique hn hA K H c D ε.inverse :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε.inverse
  have hu' : KPReducibilityExponentUnique hn hA K H c D ε :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε
  have hseg := kpSegmentContragredientStatement F n hζ hn hA H hH c hc ψ hψ D ε.inverse
  note_term hemb := ordered_embedding (K := K) (D := D) (hn := hn) (hA := hA)
    (η := ε.inverse) hr hε hclass hu hu' hseg a ha t ht X
    X.contragredient (kpGenuine_contragredient_isIrreducible (K := K) (D := D) hn X hirr)
    (SmoothRep.bidualIso (kpCover_compactOpenCofinal (G r) (D r)) X.obj
      (kpGenuine_isAdmissible_of_isIrreducible' (K := K) (D := D) hn X hirr))
  let d := hemb.choose
  let ω := hemb.choose_spec.choose
  let P := hemb.choose_spec.choose_spec.choose
  note_term hdata := hemb.choose_spec.choose_spec.choose_spec
  note_term ho := hdata.1
  note_term hP := hdata.2.1
  note_term hsub := hdata.2.2
  have hnt : Nontrivial X.obj := by
    have := (Representation.irreducible_iff_isSimpleModule_asModule X.obj.representation).mp hirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (G r).Extension) X.obj.representation.asModule
  let v := (exists_ne (0 : X.obj)).choose
  have hv : v ≠ 0 := (exists_ne (0 : X.obj)).choose_spec
  have hcmp {s : ℕ} (hs : 0 < s) (B : BlockShape s) :=
    kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs B
  have hd : d.length = 1 := by
    let j := Exists.choose hsub
    note_term hj := Exists.choose_spec hsub
    exact length_one (K := K) (D := D) (hn := hn) (hA := hA) (ε := ε) hcmp
      (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
      (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hr d (d.length_pos_of_degree_pos hr)
      a hval t ht ho ω P X hP χ ht₀ ht₁ μ hχ hs (SmoothRep.hom j)
      ⟨v, fun h => hv (hj (h.trans (map_zero (SmoothRep.hom j)).symm))⟩
  exact segmentHead_of_singleton hζ H hH hn hA c hc ψ hψ D ε d hd ω P X hP hirr hsub

end Langlands.KazhdanPatterson
