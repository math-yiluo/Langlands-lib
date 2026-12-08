import Langlands.Covering.KazhdanPatterson.KPMultisegmentPairProducts
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductFactors
import Langlands.Covering.KazhdanPatterson.KPMultisegmentSocleMultiplicityOne
import Langlands.Covering.KazhdanPatterson.KPOppositeMultiplicityOneProof
import Langlands.Covering.KazhdanPatterson.KPProductMultiplicityOneProof
import Langlands.Covering.KazhdanPatterson.KPReversedProductProof
import Langlands.Covering.KazhdanPatterson.KPSegmentHeadSupport
import Langlands.Representation.Exponents.GeometricExcessBranchFromUpper
import Langlands.Tactic.KernelApplication

/-! # Quotient exchange for ordered products of genuine segment socles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u

private theorem isQuotient_of_genuine_iso
    {E : Type u} [Group E] [TopologicalSpace E]
    {A : Type u} [CommGroup A] (ι : A →* E) (ε : FaithfulCoefficientCharacter A)
    (X P Q : GenuineSmoothRep.{u, u, u} ι ε)
    (h : X.obj.IsQuotient P.obj) (e : Nonempty (Q ≅ P)) :
    X.obj.IsQuotient Q.obj := by
  obtain ⟨e⟩ := e
  obtain ⟨f, hf⟩ := h
  let e' := (ObjectProperty.ι _).mapIso e
  exact ⟨e'.hom ≫ f, hf.comp (SmoothRep.hom_hom_surjective e')⟩

private theorem isSubrepresentation_of_oppositeQuotient
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (Y : KPGenuineSmoothRep.{u, u} σ D.topology ε) :
    letI := D.topology
    let I := (kpNormalizedInduction σ D hn ε B).obj τ
    let Ibar := (kpOppositeNormalizedInduction σ D hn ε B).obj τ
    τ.obj.IsIrreducible →
    HasJordanHolderMultiplicity ((kpNormalizedJacquet σ D hn ε B).obj I).obj.obj τ.obj.obj 1 →
    HasJordanHolderMultiplicity ((kpNormalizedJacquet σ D hn ε B).obj Ibar).obj.obj τ.obj.obj 1 →
    Y.obj.IsIrreducible → Y.obj.IsQuotient Ibar.obj → Y.obj.IsSubrepresentation I.obj := by
  intro I Ibar hτ hI hIbar hY hYq
  let _ : TopologicalSpace σ.Extension := D.topology
  obtain ⟨X, hXirr, ⟨f, hf⟩, -, -⟩ :=
    (kpInductionSocleCosocleOfJacquetMultiplicityOne F r n σ D hn ε B τ hτ).1 hI
  let Xg : KPGenuineSmoothRep.{u, u} σ D.topology ε :=
    ⟨X, GenuineSmoothRep.property_of_injective (inl σ) ε f hf I.property⟩
  have hXI : Xg.obj.IsSubrepresentation I.obj := ⟨f, hf⟩
  obtain ⟨e⟩ := kpOppositeQuotientSubrepresentation F r n σ D hn ε B τ
    hτ hI hIbar Y Xg hY hXirr hYq hXI
  exact hXI.of_iso_left ((ObjectProperty.ι _).mapIso e.symm)

section Orderings

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
    (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

/-- The last weak class of each segment in an ordering is absent from every later
segment's members. -/
def KPMultisegmentOrdering.LastClassesAvoidLaterMembers
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) : Prop :=
  ∀ i j : Fin d.length, i < j →
    ∀ t : ℕ, t < (d.segments j).val.length →
      (d.segments j).memberWeakClass t ≠ (d.segments i).lastWeakClass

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
local notation "Ind" => (fun {s : ℕ} (C : BlockShape s) => kpNormalizedInduction (Gₕ s) (D s) hn ε C)
local notation "WeakClass" => (KPWeakClass hn Kₕ H c D ε)

set_option maxHeartbeats 45000 in
include hH hψ in
private theorem jacquetTailAvoids_of_segmentSocles
    (hone : KPOneBlockProductStatement.{u}) {r : ℕ} (d : Ordering r)
    (hsep : d.LastClassesAvoidLaterMembers)
    (π : ∀ i : Fin d.length, Rep (d.shape.size i))
    (hπ : ∀ i, (d.segments i).IsSocleRepresentation (π i))
    (i : Fin d.length) (T : Fin d.length → Multiset WeakClass)
    (hT : ∀ j, i < j → IsKPWeakCuspidalSupport hn hA Kₕ H c D ε (π j) (T j)) :
    KPJacquetTailAvoids hn hA Kₕ H c D ε (π i) (∑ j ∈ Finset.univ.filter (i < ·), T j) := by
  let a := d.segments i
  let e := KPMultisegmentOrdering.singleton H hn hA c hc ψ D ε a
  obtain ⟨ω, hω⟩ := hπ i
  have hcl : e.HasCommonLastClass a.lastWeakClass := fun _ => rfl
  note_term hprod := KPMultisegmentOrdering.singleton_isSocleProduct_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε hone a ω (π i) hω
  note_term hirr := KPCuspidalSegment.socle_isIrreducible a ω (π i) hω
  have hnot : a.lastWeakClass ∉ ∑ j ∈ Finset.univ.filter (i < ·), T j := by
    intro hmem
    obtain ⟨j, hj, hjmem⟩ := Multiset.mem_sum.mp hmem
    have hij := (Finset.mem_filter.mp hj).2
    obtain ⟨ωj, hωj⟩ := hπ j
    let b := d.segments j
    have hf : KPTensorFactorsFor hn hA Kₕ H c D ε :=
      kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε
    note_term hsupport := IsKPSegmentSocle.isKPWeakCuspidalSupport_eq
      (K := Kₕ) (D := D) (hn := hn) (hA := hA) hf (d.segments j)
      (ω := ωj) (Z := π j) hωj (S := T j) (hT j hij)
    rw [hsupport] at hjmem
    obtain ⟨t, -, ht⟩ := Multiset.mem_map.mp hjmem
    have ht' : b.memberWeakClass t.val = a.lastWeakClass := by exact_conv ht
    exact hsep i j hij t.val t.isLt ht'
  note_term htail := KPMultisegmentOrdering.kpJacquetTailAvoids_of_hasCommonLastClass_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε a.val.degree_pos e a.lastWeakClass hcl ω (π i) hprod hirr hnot
  exact_conv htail

set_option maxHeartbeats 90000 in
include hH hψ in
/-- Under the separation condition for the reversed ordering, an irreducible
quotient of a product of segment socles embeds in a product of the reversed
sequence at the same central character. -/
theorem KPMultisegmentOrdering.isSubrepresentationOfSocleProduct_reverse_of_isQuotient
    (hone : KPOneBlockProductStatement.{u}) {r : ℕ} (hr : 0 < r)
    (d : Ordering r)
    (hsep : KPMultisegmentOrdering.LastClassesAvoidLaterMembers (K := Kₕ) (D := D) d.reverse)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (P Y : Rep r) (hP : d.IsSocleProduct ω P)
    (hY : letI := (D r).topology; Y.obj.IsIrreducible)
    (hYP : letI := (D r).topology; Y.obj.IsQuotient P.obj) :
    KPMultisegmentOrdering.IsSubrepresentationOfSocleProduct
      (K := Kₕ) (D' := D) d.reverse ω Y := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hP' : d.IsProductOf KPCuspidalSegment.IsSocleRepresentation ω P := by exact_conv hP
  note_term hd' := KPMultisegmentOrdering.IsProductOf.exists_of_pos hr hP'
  obtain ⟨hd, π, hπ, m, τ, hτ, ⟨eP⟩⟩ := hd'
  let B := d.shape.reverse
  let π' : ∀ i : Fin B.length, Rep (B.size i) := fun i => π i.rev
  have hirr (i : Fin d.length) : letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible :=
    (d.segments i).socle_isIrreducible (hπ i).choose (π i) (hπ i).choose_spec
  have hirr' (i : Fin B.length) : letI := (D (B.size i)).topology; (π' i).obj.IsIrreducible :=
    hirr i.rev
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  let m₀ := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr d.shape
  let m' := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr B
  note_term hv := kpTensor_centralCharacter_values (K := Kₕ) (D := D) (hn := hn) (hA := hA)
    d.shape hd hr m₀ (fun _ => rfl) hskew hrad htorus π hirr m ω τ hτ
  let value (a : Fˣ) (i : Fin d.length) : ℂ :=
    kpScalarPowerValue (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε)
      (s := d.shape.size i) (π i) a
  have hprod (a : Fˣ) : (∏ i : Fin d.length, value a i) = ∏ i : Fin d.length, value a i.rev :=
    (Equiv.prod_comp (Fin.revPerm : Fin d.length ≃ Fin d.length) (value a)).symm
  note_term hrev := exists_kpTensor_of_centralCharacter_values
    (K := Kₕ) (D := D) (hn := hn) (hA := hA) B hd hr m' (fun _ => rfl)
    hskew hrad htorus π' hirr' m' ω ⟨hv.1, fun a => (hv.2 a).trans (hprod a)⟩
  obtain ⟨τ', hτ'⟩ := hrev
  -- The original induction is the standard induction along the double reversal.
  let m'' := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr B.reverse
  have hshape : d.shape = B.reverse := (GeometricExcessBranch.reverse_reverse d.shape).symm
  have hπ'' (i : Fin d.shape.length) (j : Fin B.reverse.length) (hij : (i : ℕ) = j) :
      HEq (π i) (π' j.rev) := by
    have hk : i = j.rev.rev := (Fin.ext hij).trans (Fin.rev_rev j).symm
    change HEq (π i) (π j.rev.rev)
    exact (Sigma.mk.inj_iff.mp
      (congrArg (fun k => (⟨k, π k⟩ : Sigma (fun l : Fin d.length => Rep (d.shape.size l)))) hk)).2
  note_term htrans := exists_kpTensor_of_shape_eq (K := Kₕ) (H := H) (c := c) (D := D)
    (ε := ε) (hn := hn) (hA := hA) (B := d.shape) (B' := B.reverse)
    hshape hd hd π (fun j => π' j.rev) hπ'' m m'' ω τ hτ
  obtain ⟨τ'', hτ'', ⟨eT⟩⟩ := htrans
  note_term hop := kpReversedProduct F n hζ hn hA H hH c hc ψ hψ D ε r B hd
    π' hirr' m' m'' ω τ' τ'' hτ' hτ''
  obtain ⟨-, ⟨eRev⟩⟩ := hop
  let I : Rep r := (Ind B).obj τ'
  let Ibar : Rep r := (kpOppositeNormalizedInduction (Gₕ r) (D r) hn ε B).obj τ'
  have e : Ibar ≅ P := (eP ≪≫ eT ≪≫ eRev).symm
  have hYbar := isQuotient_of_genuine_iso (inl (Gₕ r)) ε Y P Ibar hYP ⟨e⟩
  -- The tail condition gives multiplicity one for both Jacquet modules.
  have hdiag (M : Fin B.length → Fin B.length → Multiset WeakClass)
      (hM : IsKPSupportMatrix hn hA Kₕ H c D ε B π' M) :
      ∀ i j, i ≠ j → M i j = 0 :=
    hM.eq_zero_of_ne
      (jacquetTailAvoids_of_segmentSocles hζ H hH hn hA c hc ψ hψ D ε hone
        d.reverse hsep π' (fun i => hπ i.rev))
  note_term hm := kpJacquetInductionSupportCriterion F n hζ hn hA H hH c hc ψ hψ D ε
    r B hd π' hirr' m' ω τ' hτ' hdiag
  note_term hYI := isSubrepresentation_of_oppositeQuotient
    (Gₕ r) (D r) hn ε B τ' Y hτ'.1 hm.1 hm.2 hY hYbar
  have hI : d.reverse.IsProductOf KPCuspidalSegment.IsSocleRepresentation ω I :=
    Or.inl ⟨hd, π', (fun i => hπ i.rev), m', τ', hτ', ⟨Iso.refl _⟩⟩
  have hI' : d.reverse.IsSocleProduct ω I := by exact_conv hI
  exact ⟨I, hI', hYI⟩

end Langlands.KazhdanPatterson
