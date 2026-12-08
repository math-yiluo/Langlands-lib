import Langlands.Covering.KazhdanPatterson.KPMultisegmentAdjacentReplacement
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductFactors
import Langlands.Covering.KazhdanPatterson.KPMultisegmentExhaustionOrdering
import Langlands.Covering.KazhdanPatterson.KPMultisegmentSocleMultiplicityOne
import Langlands.Covering.KazhdanPatterson.KPOppositeMultiplicityOneProof
import Langlands.Covering.KazhdanPatterson.KPSegmentIntervalUnions
import Langlands.Covering.KazhdanPatterson.KPMultisegmentPairProducts
import Langlands.Tactic.KernelApplication

/-! # Adjacent exchange for products of genuine segment socles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open CuspidalSupport.LeviAdmissibility (oneBlock)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

private theorem repLength_eq_of_genuine_iso
    {E : Type u} [Group E] [TopologicalSpace E]
    {A : Type u} [CommGroup A] (ι : A →* E) (ε : FaithfulCoefficientCharacter A)
    (X Y : GenuineSmoothRep.{u, u, u} ι ε) (h : Nonempty (X ≅ Y)) :
    repLength X.obj.representation = repLength Y.obj.representation := by
  obtain ⟨e⟩ := h
  exact repLength_congr (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e))

private theorem isSubrepresentation_of_genuine_iso
    {E : Type u} [Group E] [TopologicalSpace E]
    {A : Type u} [CommGroup A] (ι : A →* E) (ε : FaithfulCoefficientCharacter A)
    (X Y Z : GenuineSmoothRep.{u, u, u} ι ε)
    (h : X.obj.IsSubrepresentation Y.obj) (e : Nonempty (Y ≅ Z)) :
    X.obj.IsSubrepresentation Z.obj := by
  obtain ⟨e⟩ := e
  exact h.of_iso_right ((ObjectProperty.ι _).mapIso e)

private theorem isSubrepresentation_of_isIrreducibleSocle
    {E : Type u} [Group E] [TopologicalSpace E]
    (X P Z : SmoothRep.{0, u, u} ℂ E) (hX : X.IsIrreducible)
    (hXP : X.IsSubrepresentation P)
    (hZ : IsIrreducibleSocle P.representation Z.representation) :
    X.IsSubrepresentation Z := by
  obtain ⟨i, hi⟩ := hXP
  obtain ⟨e⟩ := hZ.nonempty_equiv_of_subrepresentation hX (SmoothRep.hom i) hi
  exact (SmoothRep.isSubrepresentation_self Z).of_iso_left (SmoothRep.mkIso e.symm)

private theorem scalarProduct_eq_of_listProduct_eq
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
    {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
    {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
    {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
    {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}
    (d g : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (l l' : List (KPCuspidalSegment.{u, u} hn hA K H c D ε))
    (hd : List.ofFn d.segments = l) (hg : List.ofFn g.segments = l') (x : Fˣ)
    (h : (l.map (segmentScalarProduct x)).prod = (l'.map (segmentScalarProduct x)).prod) :
    d.multisegment.scalarProduct x = g.multisegment.scalarProduct x := by
  simpa only [KPMultisegmentOrdering.multisegment, KPMultisegment.scalarProduct, hd, hg,
    Multiset.map_coe, Multiset.prod_coe] using h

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

private abbrev HilbertSegment := KPCuspidalSegment.{u, u} hn hA Kₕ H c D ε
private abbrev HilbertOrdering (r : ℕ) := KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r
private abbrev HilbertRep (r : ℕ) := KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε

local notation "Seg" => (HilbertSegment H hn hA c hc ψ D ε)
local notation "Ordering" => (HilbertOrdering H hn hA c hc ψ D ε)
local notation "Rep" => (HilbertRep H hn hA c hc ψ D ε)
local notation "Ind" => (fun {s : ℕ} (C : BlockShape s) => kpNormalizedInduction (Gₕ s) (D s) hn ε C)

local notation "SocleChoice" => (KPCuspidalSegment.IsSocleRepresentation
  (hn := hn) (hA := hA) (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε))

set_option maxHeartbeats 20000 in
include hH hψ in
/-- The product of two weakly linked segment socles has length two. -/
theorem KPMultisegmentOrdering.repLength_eq_two_of_isSocleProduct_pair
    (htwo : KPTwoSegmentProductStatement.{u})
    (a b : Seg) (d : Ordering (a.val.degree + b.val.degree))
    (hdab : List.ofFn d.segments = [a, b]) (hab : a.IsWeaklyLinked b)
    (ω : Subgroup.center (Gₕ (a.val.degree + b.val.degree)).Extension →* ℂˣ)
    (P : Rep (a.val.degree + b.val.degree)) (hP : d.IsSocleProduct ω P) :
    letI := (D (a.val.degree + b.val.degree)).topology
    repLength P.obj.representation = 2 := by
  let r := a.val.degree + b.val.degree
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hr : 0 < r := Nat.add_pos_left a.val.degree_pos _
  have hcoh := isCoherent_isSocleRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hP' : d.IsProductOf SocleChoice ω P := by exact_conv hP
  note_term ht := KPMultisegmentOrdering.IsProductOf.exists_pairTensor_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε (r := r) hr SocleChoice hcoh d a b hdab rfl ω P hP'
  obtain ⟨X₁, X₂, m, τ, ⟨ω₁, h₁⟩, ⟨ω₂, h₂⟩, hτ, he⟩ := ht
  have hh := htwo F n hζ hn hA H hH c hc ψ hψ D ε a b ω
  have hh₁ := hh.1 ω₁ ω₂ X₁ X₂ h₁ h₂ m τ hτ
  have hh₂ := hh₁.1 hab
  clear hh₁ hh htwo
  let C := BlockShape.ofPair a.val.degree b.val.degree a.val.degree_pos b.val.degree_pos
    (rfl : a.val.degree + b.val.degree = r)
  let Q : Rep r := (Ind C).obj τ
  have hPQ : Nonempty (P ≅ Q) := by exact_conv he
  have hlen : repLength Q.obj.representation = 2 := by exact_conv hh₂
  have hcongr := repLength_eq_of_genuine_iso (inl (Gₕ r)) ε P Q hPQ
  have hres := hcongr.trans hlen
  exact_conv hres

set_option maxHeartbeats 60000 in
include hH hψ in
/-- The irreducible subrepresentation of a weakly preceding pair embeds in the product for
the intersection followed by the union, with the intersection omitted when empty. This
replacement preserves the degree and central character and increases the sum of degree squares. -/
theorem KPMultisegmentOrdering.exists_largerWeight_of_isSubrepresentation_of_pair
    (hS : KPSegmentSocleHeadStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    (a b : Seg) (d : Ordering (a.val.degree + b.val.degree))
    (hdab : List.ofFn d.segments = [a, b])
    (hab : a.WeaklyPrecedes b)
    (ω : Subgroup.center (Gₕ (a.val.degree + b.val.degree)).Extension →* ℂˣ)
    (P Y : Rep (a.val.degree + b.val.degree))
    (hP : d.IsSocleProduct ω P)
    (hY : letI := (D (a.val.degree + b.val.degree)).topology; Y.obj.IsIrreducible)
    (hYP : letI := (D (a.val.degree + b.val.degree)).topology; Y.obj.IsSubrepresentation P.obj) :
    ∃ g : Ordering (a.val.degree + b.val.degree), g.IsSubrepresentationOfSocleProduct ω Y ∧
      kpSegmentDegreeSquareSum [a, b] < kpSegmentDegreeSquareSum (List.ofFn g.segments) := by
  let r := a.val.degree + b.val.degree
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hr : 0 < r := Nat.add_pos_left a.val.degree_pos _
  have hcoh := isCoherent_isSocleRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hP' : d.IsProductOf SocleChoice ω P := by exact_conv hP
  note_term ht := KPMultisegmentOrdering.IsProductOf.exists_pairTensor_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε (r := r) hr SocleChoice hcoh d a b hdab rfl ω P hP'
  obtain ⟨X₁, X₂, m, τ, hX₁, hX₂, hτ, he⟩ := ht
  obtain ⟨ω₁, h₁⟩ := hX₁
  obtain ⟨ω₂, h₂⟩ := hX₂
  have hh := htwo F n hζ hn hA H hH c hc ψ hψ D ε a b ω
  have hpair := hh.1 ω₁ ω₂ X₁ X₂ h₁ h₂ m τ hτ
  let C := BlockShape.ofPair a.val.degree b.val.degree a.val.degree_pos b.val.degree_pos
    (rfl : a.val.degree + b.val.degree = r)
  let I : Rep r := (Ind C).obj τ
  have he' : Nonempty (P ≅ I) := by exact_conv he
  have hi := isSubrepresentation_of_genuine_iso (inl (Gₕ r)) ε Y P I hYP he'
  have hcmp {s : ℕ} (hs : 0 < s) (B : BlockShape s) :=
    kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs B
  note_term hω := KPMultisegmentOrdering.IsSocleProduct.isCompatible
    (K := Kₕ) (D := D) (ε := ε) (hn := hn) (hA := hA) hcmp
    (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
    (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hr hP
  note_term hExp := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε
  note_term hunit := exists_scalar_abs_lt_one (F := F)
  obtain ⟨v, hv⟩ := hunit
  note_term hsegs := KPCuspidalSegment.WeaklyPrecedes.exists_union_intersection
    (hn := hn) (hA := hA) (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε)
    (A := a) (B := b) hab
  obtain ⟨E, U, hAE, hEB, hU, hAU, hBU, hJ⟩ := hsegs
  obtain ⟨-, -, hSocles⟩ := hpair
  note_term hUnion := hSocles E hAE hEB U hU
  obtain ⟨hInter, hDis⟩ := hUnion
  rcases hJ with ⟨hdis, hUr⟩ | ⟨J, hJ, hJr⟩
  · note_term hDsj := hDis hdis
    obtain ⟨h, hSoc⟩ := hDsj
    have hdeg : KPMultisegment.degree ([U] : KPMultisegment hn hA Kₕ H c D ε) = r := by
      simpa only [KPMultisegment.degree_coe, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] using hUr
    let g := KPMultisegmentOrdering.ofListOfDegree [U] hdeg
    have hg : List.ofFn g.segments = [U] := KPMultisegmentOrdering.ofFn_ofListOfDegree _ _
    have hscal (x : Fˣ) : d.multisegment.scalarProduct x = g.multisegment.scalarProduct x := by
      note_term hv' := KPCuspidalSegment.segmentScalarProduct_mul_eq_of_union_disjoint
        (K := Kₕ) (D := D) (A := a) (E := E) (B := b) (U := U) hExp x v hv hAE hU hdis
      refine scalarProduct_eq_of_listProduct_eq
        (K := Kₕ) (D := D) (r := r) d g [a, b] [U] hdab hg x ?_
      simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using hv'
    note_term hωg := KPMultisegmentOrdering.isCompatible_of_scalarProduct_eq_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε (r := r) hr d g ω hω hscal
    have hZ := KPMultisegmentOrdering.exists_singletonSocle_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hS hone U h g hg ω hωg
    obtain ⟨Z, hZ, hProd⟩ := hZ
    let Z' : Rep r := Eq.ndrec (motive := Rep) Z h
    have hS' := hSoc Z hZ
    have hSZ : IsIrreducibleSocle I.obj.representation Z'.obj.representation := by exact_conv hS'
    have hYZ := isSubrepresentation_of_isIrreducibleSocle Y.obj I.obj Z'.obj hY hi hSZ
    have hProd' : g.IsSocleProduct ω Z' := by exact_conv hProd
    refine ⟨g, ⟨Z', hProd', hYZ⟩, ?_⟩
    rw [hg]
    simpa [kpSegmentDegreeSquareSum] using kp_degreeSquareSum_lt_of_union (intersection := 0)
      hAU hBU (by simpa using hUr)
  · note_term hInt := hInter J hJ
    obtain ⟨h, hSoc⟩ := hInt
    have hdeg : KPMultisegment.degree ([J, U] : KPMultisegment hn hA Kₕ H c D ε) = r := by
      simpa only [KPMultisegment.degree_coe, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero] using hJr
    let g := KPMultisegmentOrdering.ofListOfDegree [J, U] hdeg
    have hg : List.ofFn g.segments = [J, U] := KPMultisegmentOrdering.ofFn_ofListOfDegree _ _
    have hscal (x : Fˣ) : d.multisegment.scalarProduct x = g.multisegment.scalarProduct x := by
      note_term hv' := KPCuspidalSegment.segmentScalarProduct_mul_eq_of_union_inter
        (K := Kₕ) (D := D) (A := a) (E := E) (B := b) (U := U) (J := J) hExp x v hv hAE hU hJ
      refine scalarProduct_eq_of_listProduct_eq
        (K := Kₕ) (D := D) (r := r) d g [a, b] [J, U] hdab hg x ?_
      simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using hv'
    note_term hωg := KPMultisegmentOrdering.isCompatible_of_scalarProduct_eq_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε (r := r) hr d g ω hω hscal
    note_term hQG := KPMultisegmentOrdering.exists_socleProduct_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε hS (r := r) hr g ω hωg
    obtain ⟨Q, hQ⟩ := hQG
    have hQ' : g.IsProductOf SocleChoice ω Q := by exact_conv hQ
    note_term ht' := KPMultisegmentOrdering.IsProductOf.exists_pairTensor_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε (r := r) hr SocleChoice hcoh g J U hg h ω Q hQ'
    obtain ⟨XJ, XU, m', τ', hXJ, hXU, hτ', heQ⟩ := ht'
    obtain ⟨ωJ, hXJ⟩ := hXJ
    obtain ⟨ωU, hXU⟩ := hXU
    let C' := BlockShape.ofPair J.val.degree U.val.degree J.val.degree_pos U.val.degree_pos h
    let I' : Rep r := (Ind C').obj τ'
    note_term hS' := hSoc ωJ ωU XJ XU hXJ hXU m'
    have hSoc' :
        ∀ σ : KPGenuineLeviSmoothRep.{u, u} (Gₕ r) (D r).topology ε C',
        IsGenuineMetaplecticTensorProduct C' n (Gₕ r) hn (D r) ε
          (fun i => Kₕ (C'.size i)) H c m' hA (fun i => D (C'.size i)) Nat.zero_lt_two
          (blockPairFamily (T := Rep) J.val.degree_pos U.val.degree_pos h XJ XU) ω σ →
        IsIrreducibleSocle I.obj.representation ((Ind C').obj σ).obj.representation := by
      exact_conv hS'
    note_term hSI' := hSoc' τ' hτ'
    have hYI' := isSubrepresentation_of_isIrreducibleSocle Y.obj I.obj I'.obj hY hi hSI'
    have heQ' : Nonempty (Q ≅ I') := by exact_conv heQ
    have hYQ := isSubrepresentation_of_genuine_iso (inl (Gₕ r)) ε Y I' Q hYI'
      (heQ'.map Iso.symm)
    refine ⟨g, ⟨Q, hQ, hYQ⟩, ?_⟩
    rw [hg]
    have hw := kp_degreeSquareSum_lt_of_union (intersection := J.val.degree)
      hAU hBU ((Nat.add_comm _ _).trans hJr)
    simpa only [kpSegmentDegreeSquareSum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, Nat.add_comm (U.val.degree ^ 2) (J.val.degree ^ 2)] using hw

section

variable {H hn hA c hc ψ D ε}

/-- The given representation is a subquotient of a product of the segment socles in
the specified order with central character `ω`. -/
def KPMultisegmentOrdering.IsSubquotientOfSocleProduct
    {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
    {D' : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
      (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
    {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D' ε r)
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (Y : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D' r).topology ε) :
    Prop :=
  ∃ P : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D' r).topology ε,
    d.IsSocleProduct ω P ∧
      letI := (D' r).topology
      Y.obj.IsSubquotient P.obj

end

end Langlands.KazhdanPatterson
