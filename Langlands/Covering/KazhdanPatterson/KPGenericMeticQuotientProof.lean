import Langlands.Covering.KazhdanPatterson.KPGenericMeticQuotientStatement
import Langlands.Covering.KazhdanPatterson.KPTemperedProductScalars
import Langlands.Representation.Classification.CuspidalScalarNorm
import Langlands.Representation.Classification.GenericSegmentProductExhaustionProof
import Langlands.Representation.Classification.SegmentEssentialSquareIntegrableClassificationProof
import Langlands.Representation.Classification.SegmentHeadProductComparison
import Langlands.Representation.Classification.SegmentHeadSupportSplit
import Langlands.Representation.Classification.SupercuspidalSupportUniquenessProof
import Langlands.Representation.Classification.UnlinkedCuspidalContentInjectivityProof
import Langlands.LocalField.PadicRealization
import Langlands.JacquetLanglands.PadicSquareIntegrabilityComparison

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Classification GeneralLinear JacquetLanglands HarmonicAnalysis PadicField.TopologicalData

namespace MeticQuotient

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p} {T : F.TopologicalData}
  {n : ℕ} [NeZero n]

private theorem scalar_twist (T : F.TopologicalData) (r : ℕ) (s : ℝ)
    (ζ : rootsOfUnity n F.Carrier) :
    T.determinantPowerCharacter r s (GeneralLinear.scalar ζ.val) = 1 := by
  apply ker_le_realPowerCharacter_ker (T.determinantNorm r) s
  rw [MonoidHom.mem_ker, ← pow_eq_one_iff_left (NeZero.ne n), ← map_pow, ← map_pow,
    (mem_rootsOfUnity _ _).mp ζ.property, map_one, map_one]

private theorem member_value (Δ : T.Segment.{0,0}) (i : ℕ) (ζ : rootsOfUnity n F.Carrier) :
    (Δ.member i).scalarCharacter ζ = Δ.base.scalarCharacter ζ := by
  let := T.topology
  have h := (Δ.base.twist (i : ℝ)).scalarCharacter_eq_of_isRepresentedBy
    (SegmentHeadSupport.twistRep T (i : ℝ) Δ.base.representative)
    (SegmentHeadSupport.isRepresentedBy_twistRep T _ Δ.base.isRepresentedBy_representative)
    _ (hasScalarCharacter_twist _ Δ.base.scalarCharacter_acts)
  rw [Segment.member, h, MonoidHom.mul_apply, MonoidHom.comp_apply, scalar_twist, mul_one]

private def headCharacter (Δ : T.Segment.{0,0}) : F.Carrierˣ →* ℂˣ :=
  Δ.base.scalarCharacter ^ Δ.length *
    (T.determinantPowerCharacter Δ.degree (((Δ.length : ℝ) - 1) / 2)).comp GeneralLinear.scalar

private theorem headCharacter_acts (Δ : T.Segment.{0,0})
    (π : let := T.topology; SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : T.IsSegmentHead Δ π) :
    let := T.topology
    HasScalarCharacter π.representation GeneralLinear.scalar (headCharacter Δ) :=
  (segmentConstituentCentralCharacter F T Δ _ Δ.base.representative
    Δ.base.isRepresentedBy_representative Δ.base.scalarCharacter_acts).2.2 π
      (.inr hπ.isSegmentQuotient)

private theorem head_value (Δ : T.Segment.{0,0}) (ζ : rootsOfUnity n F.Carrier) :
    headCharacter Δ ζ = Δ.base.scalarCharacter ζ ^ Δ.length := by
  rw [headCharacter, MonoidHom.mul_apply, MonoidHom.comp_apply, scalar_twist, mul_one,
    MonoidHom.pow_apply]

private theorem trivial_on_content {r : ℕ} (d : T.SegmentProductDatum.{0,0} r)
    (hc : ∀ i : ℕ, 1 < i → i ≤ r → Nat.Coprime n i)
    (h : ∀ j, ∀ ζ : rootsOfUnity n F.Carrier, headCharacter (d.segments j) ζ = 1)
    (σ : T.CuspidalDatum.{0,0}) (hσ : σ ∈ d.multisegment.cuspidalContent)
    (ζ : rootsOfUnity n F.Carrier) : σ.scalarCharacter ζ = 1 := by
  obtain ⟨Δ, hΔ, i, _, rfl⟩ := (Multisegment.mem_cuspidalContent_iff _ _).mp hσ
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hΔ)
  rw [member_value]
  have hle : (d.segments j).degree ≤ r :=
    (Finset.single_le_sum (f := fun k => (d.segments k).degree)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq d.degree_sum
  have hcop : Nat.Coprime n (d.segments j).length := by
    rcases eq_or_lt_of_le (show 1 ≤ (d.segments j).length from (d.segments j).length_pos) with he | hl
    · rw [← he]; exact Nat.coprime_one_right _
    exact hc _ hl ((Nat.le_mul_of_pos_right _ (d.segments j).rank_pos).trans hle)
  apply orderOf_eq_one_iff.mp
  apply Nat.eq_one_of_dvd_coprimes hcop
  · apply orderOf_dvd_of_pow_eq_one
    rw [← map_pow, show ζ.val ^ n = 1 from ζ.property, map_one]
  · exact orderOf_dvd_of_pow_eq_one ((head_value (d.segments j) ζ).symm.trans (h j ζ))

omit [NeZero n] in
/-- Re-express a product with essentially square-integrable factors as a product of
segment heads. The quotient map is retained through the change of block indices. -/
private theorem present {r : ℕ} (T : F.TopologicalData) (B : BlockShape r)
    (X : let := T.topology; ∀ i, SmoothRep.{0,0,0} ℂ (GeneralLinear (B.size i) F.Carrier))
    (ω : Fin B.length → F.Carrierˣ →* ℂˣ)
    (π : let := T.topology; SmoothRep.{0,0,0} ℂ (GeneralLinear r F.Carrier)) :
    let := T.topology
    (∀ i, (X i).IsIrreducible) →
    (∀ i, T.IsEssentiallySquareIntegrable (X i).representation) →
    (∀ i, HasScalarCharacter (X i).representation GeneralLinear.scalar (ω i)) →
    (∀ i, ∀ ζ : rootsOfUnity n F.Carrier, ω i ζ = 1) →
    SmoothRep.IsQuotient π ((T.normalizedProductInductionFunctor B).obj X) →
    ∃ d : T.SegmentProductDatum.{0,0} r, d.HasSegmentHeads ∧
      (∀ j, ∀ ζ : rootsOfUnity n F.Carrier, headCharacter (d.segments j) ζ = 1) ∧
      SmoothRep.IsQuotient π d.induced := by
  let := T.topology
  obtain ⟨l, size, pos, sum⟩ := B
  dsimp only
  intro hi hs hω hζ hq
  choose Δ hdeg hhead using fun i : Fin l =>
    (segmentEssentialSquareIntegrableClassification F T (size i) (pos i) (X i) (hi i)).mp (hs i)
  have he : (fun i => (Δ i).degree) = size := funext hdeg
  subst size
  let d : T.SegmentProductDatum.{0,0} r := ⟨l, Δ, sum, X⟩
  have hd : d.HasSegmentHeads := fun i => hhead i
  refine ⟨d, hd, fun j ζ => ?_, hq⟩
  rw [kp_scalarCharacter_unique (hi j) (headCharacter_acts _ _ (hd j)) (hω j)]
  exact hζ j ζ

private theorem padic_metic_quotient (T : F.TopologicalData) (n : ℕ) [NeZero n] (r' : ℕ)
    (hc : ∀ i : ℕ, 1 < i → i ≤ r' + 1 → Nat.Coprime n i)
    {A W : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GeneralLinear (r' + 1) F.Carrier) A)
    (π : Representation ℂ (GeneralLinear (r' + 1) F.Carrier) W)
    (ψ : let := T.topology; UnitaryAdditiveCharacter F.Carrier) :
    let := T.topology
    let := T.valuativeRel
    have := T.localField
    IsKPMeticRepresentation n ρ → Whittaker.IsGeneric ψ r' π →
    ∀ q : ρ.IntertwiningMap π, Function.Surjective q → IsKPMeticRepresentation n π := by
  let := T.topology
  let := T.valuativeRel
  have := T.localField
  dsimp only
  rintro ⟨B, V, hV, mV, τ, ω, hτ, ⟨e⟩⟩ hπ q hq
  let P := SmoothRep.of π hπ.2.1.1
  let X := fun i => SmoothRep.of (τ i) (hτ i).2.1.isAdmissible.1
  let Y := (T.normalizedProductInductionFunctor B).obj X
  let E : ρ.Equiv Y.representation := e
  have hquot : SmoothRep.IsQuotient P Y :=
    ⟨SmoothRep.ofHom (q.comp E.symm.toIntertwiningMap), hq.comp E.symm.surjective⟩
  obtain ⟨d, hd, hζ, hpd⟩ := present (n := n) T B X ω P (fun i => (hτ i).1)
    (fun i => (isEssentiallySquareIntegrable_iff_padic T _).mp (hτ i).2.1)
    (fun i => (hτ i).2.2.1) (fun i => (hτ i).2.2.2) hquot
  obtain ⟨g, hg, _, ⟨iso⟩⟩ := (genericSegmentProductExhaustion T ψ r' P).mp hπ
  let G : π.Equiv g.induced.representation := SmoothRep.equivOfIso iso
  have hpg : SmoothRep.IsQuotient P g.induced :=
    ⟨SmoothRep.ofHom G.symm.toIntertwiningMap, G.symm.surjective⟩
  have heq := glSupercuspidalSupportUniqueness p F T _ (Nat.succ_pos r') P hπ.1 _ _
    (segmentHeadProductSubquotientCuspidalSupportIndependent T g hg P hπ.1 hpg.isSubquotient)
    (segmentHeadProductSubquotientCuspidalSupportIndependent T d hd P hπ.1 hpd.isSubquotient)
  refine ⟨g.shape, fun i => ↥(g.blocks i), fun i => inferInstance, fun i => inferInstance,
    fun i => (g.blocks i).representation, fun i => headCharacter (g.segments i), ?_, ⟨G⟩⟩
  intro i
  refine ⟨(hg i).isIrreducible, (isEssentiallySquareIntegrable_iff_padic T _).mpr
    (segmentSpecialEssentialSquareIntegrability F T _ _ (hg i).isSegmentQuotient),
    headCharacter_acts _ _ (hg i), fun ζ => ?_⟩
  have hm : (g.segments i).base ∈ d.multisegment.cuspidalContent := by
    rw [← heq, Multisegment.mem_cuspidalContent_iff]
    exact ⟨g.segments i, Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩),
      (g.segments i).base_mem_support⟩
  rw [head_value, trivial_on_content d hc hζ _ hm ζ, one_pow]

end MeticQuotient

/-- Meticity passes to generic quotients when the order is prime to every
possible segment length. -/
theorem kpGenericMeticQuotient : KPGenericMeticQuotientStatement := by
  intro K _ _ _ _ _ n _ r' hc A W _ _ _ _ ρ π ψ
  let L := LocalFieldData.ofInstances K
  let p := ringChar L.ResidueField
  have : Fact p.Prime := ⟨L.residueCharacteristic_prime⟩
  have : CharP L.ResidueField p := ⟨ringChar.spec L.ResidueField⟩
  exact MeticQuotient.padic_metic_quotient (L.toPadicTopologicalData p) n r' hc ρ π ψ

end Langlands.KazhdanPatterson
