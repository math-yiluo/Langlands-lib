import Langlands.Covering.KazhdanPatterson.KPMultisegmentCosocleOrdering
import Langlands.Covering.KazhdanPatterson.KPMultisegmentSocleExhaustion
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductDuality
import Langlands.Representation.Classification.HeadTargetTransport

/-! # Exhaustion of the genuine irreducibles by multisegment heads -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter IsIrreducibleHead IsIrreducibleSocle
  isIrreducibleHead_self)

attribute [local instance] trivialCoefficientAction

universe u

private theorem isIrreducibleHead_of_irreducible_of_socle
    {E V W : Type u} [Group E] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ E V} {π : Representation ℂ E W}
    (hρ : ρ.IsIrreducible) (hs : IsIrreducibleSocle ρ π) : IsIrreducibleHead ρ π := by
  obtain ⟨e⟩ := hs.nonempty_equiv_of_subrepresentation hρ
    (Representation.IntertwiningMap.id ρ) Function.injective_id
  exact (isIrreducibleHead_self ρ hρ).of_targetEquiv e

section Orderings

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
    (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s)
  (_root_.Langlands.KazhdanPatterson.determinantTwist H c))

/-- The representation is a quotient of a product of one-position segment heads
at the given central character. -/
def IsQuotientOfLengthOneCosocleProduct
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε) : Prop :=
  ∃ d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r,
    d.HasLengthOneSegments ∧ d.IsQuotientOfCosocleProduct ω X

private theorem lengthOneCosocleQuotient_of_obj_iso
    {ε' : FaithfulCoefficientCharacter (rootsOfUnity n F)} (he : ε = ε')
    {ω : Subgroup.center (G r).Extension →* ℂˣ}
    {X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε}
    {Y : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε'}
    (e : letI := (D r).topology; X.obj ≅ Y.obj)
    (hX : IsQuotientOfLengthOneCosocleProduct (hn := hn) (hA := hA)
      (K := K) (H := H) (c := c) (D := D) (ε := ε) ω X) :
    IsQuotientOfLengthOneCosocleProduct (hn := hn) (hA := hA)
      (K := K) (H := H) (c := c) (D := D) (ε := ε') ω Y := by
  let _ : TopologicalSpace (G r).Extension := (D r).topology
  subst ε'
  obtain ⟨d, hd, P, hP, hXP⟩ := hX
  exact ⟨d, hd, P, hP, hXP.of_iso_left e⟩

set_option maxHeartbeats 30000 in
private theorem isKPSegmentHead_of_isKPSegmentSocle_of_length_one [NeZero n]
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (a : KPCuspidalSegment.{u, u} hn hA K H c D ε) (ha : a.val.length = 1)
    {ω : Subgroup.center (G a.val.degree).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} (G a.val.degree) (D a.val.degree).topology ε}
    (hZ : IsKPSegmentSocle hn hA K H c D ε a.val ω Z) :
    IsKPSegmentHead hn hA K H c D ε a.val ω Z := by
  let _ : TopologicalSpace (G a.val.degree).Extension := (D a.val.degree).topology
  let hrd := a.rank_eq_degree_of_length_eq_one ha
  let π := rankCastRep K H c ε D hrd (a.val.member 0)
  have hπ := rankCastRep_isIrreducible K H c ε D hrd _
    (KPSegment.member_isIrreducible a.val 0 a.property.1.1)
  have hB : a.val.shape =
      CuspidalSupport.LeviAdmissibility.oneBlock a.val.degree a.val.degree_pos :=
    BlockShape.ext_of_size ha fun _ => hrd
  have hα : HEq a.val.factors (fun _ : Fin 1 => π) := by
    refine heq_const_of_eq_oneBlock (K := K) (H := H) (c := c) (D := D) (ε := ε)
      a.val.degree_pos hB a.val.factors π fun i => ?_
    have hi : (i : ℕ) = 0 := by
      have := i.isLt
      change (i : ℕ) < a.val.length at this
      omega
    exact (heq_of_eq ((KPSegment.factors_apply a.val i).trans
      (congrArg a.val.member hi))).trans (heq_rankCastRep K H c ε D hrd _).symm
  obtain ⟨m, τ, hτ, hs⟩ := hZ
  let I := (kpNormalizedInduction (G a.val.degree) (D a.val.degree) hn ε a.val.shape).obj τ
  note_term hprod := IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct
    (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
    (B := a.val.shape) (π := a.val.factors) (ω := ω) (m := m) (τ := τ) hτ
  note_term transport := IsKPInducedProduct.of_shape_eq
    (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
    (B := a.val.shape) (hB := a.val.length_pos) (π := a.val.factors)
    (B' := CuspidalSupport.LeviAdmissibility.oneBlock a.val.degree a.val.degree_pos)
    (π' := fun _ => π) (ω := ω) (P := I) hB Nat.one_pos
  note_dom transport' := transport
  · exact_conv hα
  note_dom hprod' := transport'
  · exact_conv hprod
  note_term hw := hcalc.isKPWeaklyEquivalent_of_oneBlock
    (π := π) (ω := ω) (P := I) a.val.degree_pos hπ hprod'
  have hI : I.obj.IsIrreducible := kpGenuine_isIrreducible_of_isKPWeaklyEquivalent
    (K := K) (H := H) (c := c) (D := D) (ε := ε) (hn := hn) (x := π) (y := I) hw hπ
  note_term toHead := isIrreducibleHead_of_irreducible_of_socle
    (ρ := I.obj.representation) (π := Z.obj.representation) hI
  note_dom hHead := toHead
  · exact_conv hs
  refine ⟨m, τ, ?_, ?_⟩
  · exact_conv hτ
  · exact_conv hHead

end Orderings

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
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

private abbrev HilbertOrdering (r : ℕ) := KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r
private abbrev HilbertRep (r : ℕ) := KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε

local notation "Ordering" => (HilbertOrdering H hn hA c hc ψ D ε)
local notation "Rep" => (HilbertRep H hn hA c hc ψ D ε)

private theorem isCosocleProduct_of_length_one_socleProduct
    (hcalc : KPProductCalculus hn hA Kₕ H c D ε)
    {r : ℕ} (d : Ordering r) (hd : d.HasLengthOneSegments)
    {ω : Subgroup.center (Gₕ r).Extension →* ℂˣ}
    {P : Rep r} (hP : d.IsSocleProduct ω P) :
    d.IsCosocleProduct ω P := by
  rcases hP with ⟨hpos, Z, hZ, m, τ, hτ, e⟩ | hzero
  · refine Or.inl ⟨hpos, Z, fun i => ?_, m, τ, hτ, e⟩
    obtain ⟨χ, hZi⟩ := hZ i
    exact ⟨χ, isKPSegmentHead_of_isKPSegmentSocle_of_length_one
      (hn := hn) (hA := hA) (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε) hcalc (d.segments i) (hd i) hZi⟩
  · exact Or.inr hzero

set_option maxHeartbeats 120000 in
include hH hψ in
/-- Every genuine irreducible of positive rank is a quotient of an ordered product
of one-position segment heads at its central character. -/
theorem isQuotientOfLengthOneCosocleProduct_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    {r : ℕ} (hr : 0 < r) (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (X : Rep r) (hX : letI := (D r).topology; X.obj.IsIrreducible)
    (hω : letI := (D r).topology
      HasScalarCharacter X.obj.representation (Subgroup.center (Gₕ r).Extension).subtype ω) :
    IsQuotientOfLengthOneCosocleProduct (hn := hn) (hA := hA)
      (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε) ω X := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  let _ : IsTopologicalGroup (Gₕ r).Extension := (D r).isTopologicalGroup
  let hG := kpCover_compactOpenCofinal (Gₕ r) (D r)
  have hXa : X.obj.IsAdmissible := by
    note_term hsupp := (kpCuspidalSupport F r n (Gₕ r) (D r) hn ε).1 X hX
    obtain ⟨B, τ, hτi, _, ⟨f, hf⟩, _⟩ := hsupp
    note_term hτa := leviPreimage_isAdmissible_of_isIrreducible (Gₕ r) (D r) hn B τ.obj hτi
    note_term hIa := kpNormalizedInduction_isAdmissible (Gₕ r) (D r) hn ε B τ hτa
    exact isAdmissible_of_injective (SmoothRep.hom f) hf hIa
  have hXv : X.contragredient.obj.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff hG X.obj hXa).mpr hX
  have hωv : HasScalarCharacter X.contragredient.obj.representation
      (Subgroup.center (Gₕ r).Extension).subtype ω⁻¹ := by
    intro z ℓ
    change SmoothDual X.obj.representation at ℓ
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    change ℓ.val (X.obj.representation z.val⁻¹ v) = (ω⁻¹ z : ℂ) • ℓ.val v
    have hv : X.obj.representation z.val⁻¹ v = (ω z⁻¹ : ℂ) • v := hω z⁻¹ v
    rw [hv, map_smul, map_inv, MonoidHom.inv_apply]
  note_term hstart := KPMultisegmentOrdering.exists_lengthOneSegments_of_isIrreducible
    hζ H hH hn hA c hc ψ hψ D ε.inverse hassoc hone hr ω⁻¹ X.contragredient hXv hωv
  obtain ⟨d, hd, P, hP, ⟨f, hf⟩⟩ := hstart
  have hcalc := kpProductCalculus hassoc hone F n hζ hn hA H hH c hc ψ hψ D ε.inverse
  note_term hhead := isCosocleProduct_of_length_one_socleProduct H hn hA c hc ψ D ε.inverse
    hcalc d hd hP
  have hseg (i : Fin d.length) :=
    kpSegmentContragredientStatement_of_socleHead hS F n hζ hn hA H hH c hc ψ hψ D ε.inverse
      (d.segments i)
  note_term hPv := KPMultisegmentOrdering.IsCosocleProduct.contragredient_of_pos
    (d.length_pos_of_degree_pos hr) hseg hhead
  have hχ : (ω⁻¹)⁻¹ = ω := inv_inv ω
  have hPv' : d.contragredient.IsCosocleProduct ω P.contragredient := hχ ▸ hPv.1
  have hq : X.contragredient.contragredient.obj.IsQuotient P.contragredient.obj :=
    ⟨SmoothRep.contragredientHom f, contragredientMap_surjective_of_injective_of_compact_cofinal hG
      X.contragredient.obj.isSmooth P.obj.isSmooth (SmoothRep.hom f) hf⟩
  have hY : IsQuotientOfLengthOneCosocleProduct (hn := hn) (hA := hA)
      (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε.inverse.inverse) ω
      X.contragredient.contragredient := ⟨d.contragredient, hd, P.contragredient, hPv', hq⟩
  have he : ε.inverse.inverse = ε := Subtype.ext (inv_inv ε.val)
  exact lengthOneCosocleQuotient_of_obj_iso (hn := hn) (hA := hA)
    (K := Kₕ) (H := H) (c := c) (D := D)
    he (SmoothRep.bidualIso hG X.obj hXa).symm hY

set_option maxHeartbeats 60000 in
include hH hψ in
/-- In positive rank, the Langlands head realizations exhaust the genuine
irreducibles with their central characters. -/
theorem kpLanglandsHeadExhausts_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u}) (hassoc : KPProductAssociativityStatement.{u})
    (hone : KPOneBlockProductStatement.{u}) (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u}) (hfac : KPProductConstituentFactorsStatement.{u})
    (hunl : KPUnlinkedProductIrreducibilityStatement.{u}) (hmult : KPProductMultiplicityOneStatement.{u})
    {r : ℕ} (hr : 0 < r) :
    KPRealizationExhausts (hn := hn) (hA := hA) (K := Kₕ) (D := D)
      (fun d : Ordering r => d.IsLanglandsHead) := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  intro X ω hX hω
  note_term hstart := isQuotientOfLengthOneCosocleProduct_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone hr ω X hX hω
  obtain ⟨d₀, -, h₀⟩ := hstart
  note_term hord := KPMultisegmentOrdering.exists_precedenceOrdered_of_isQuotientOfCosocleProduct
    hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone hcomm htwo hfac hr ω X hX d₀ h₀
  obtain ⟨d, hd, P, hP, ⟨q, hq⟩⟩ := hord
  note_term hhead := KPMultisegmentOrdering.exists_irreducibleHead_of_isCosocleProduct_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone hcomm htwo hunl hmult hr d hd ω P hP
  obtain ⟨L, hL, -, -⟩ := hhead
  obtain ⟨e⟩ := hL.nonempty_equiv_of_quotient hX (SmoothRep.hom q) hq
  have hcmp {s : ℕ} (hs : 0 < s) (B : BlockShape s) :=
    kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs B
  note_term hcompat := KPMultisegmentOrdering.IsCosocleProduct.isCompatible
    (K := Kₕ) (D := D) (ε := ε) (hn := hn) (hA := hA) hcmp
    (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
    (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hr hP
  exact ⟨d, hcompat, hd, P, hP, hL.of_targetEquiv e.symm⟩

end Langlands.KazhdanPatterson
