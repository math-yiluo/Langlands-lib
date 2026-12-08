import Langlands.Covering.KazhdanPatterson.KPMultisegmentAdjacentReplacement
import Langlands.Covering.KazhdanPatterson.KPMultisegmentExhaustionOrdering
import Langlands.Covering.KazhdanPatterson.KPMultisegmentPairProducts
import Langlands.Covering.KazhdanPatterson.KPInductionSocleTransfer
import Langlands.Covering.KazhdanPatterson.KPSegmentInducingData
import Langlands.Covering.KazhdanPatterson.KPSegmentIntervalUnions
import Langlands.Tactic.KernelApplication

/-! # Quotient exchange for products of genuine segment heads -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open CuspidalSupport.LeviAdmissibility (oneBlock)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

section Orderings

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul
    (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

/-- The given representation is a quotient of a product of the segment heads
in the specified order with central character `ω`. -/
def KPMultisegmentOrdering.IsQuotientOfCosocleProduct
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (Y : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε) :
    Prop :=
  ∃ P : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε,
    d.IsCosocleProduct ω P ∧
      letI := (D r).topology
      Y.obj.IsQuotient P.obj

private theorem scalarProduct_eq_of_listProduct_eq
    (d g : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (l l' : List (KPCuspidalSegment.{u, u} hn hA K H c D ε))
    (hd : List.ofFn d.segments = l) (hg : List.ofFn g.segments = l') (x : Fˣ)
    (h : (l.map (segmentScalarProduct x)).prod = (l'.map (segmentScalarProduct x)).prod) :
    d.multisegment.scalarProduct x = g.multisegment.scalarProduct x := by
  simpa only [KPMultisegmentOrdering.multisegment, KPMultisegment.scalarProduct, hd, hg,
    Multiset.map_coe, Multiset.prod_coe] using h

private theorem isCosocleProduct_of_inducedProduct
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) (hd : 0 < d.length)
    (π : ∀ i : Fin d.length, KPGenuineSmoothRep.{u, u}
      ((K (d.shape.size i)).pointwiseMul (determinantTwist H c)) (D (d.shape.size i)).topology ε)
    (hπ : ∀ i, (d.segments i).IsHeadRepresentation (π i))
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (L : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε)
    (h : IsKPInducedProduct hn hA K H c D ε d.shape hd π ω L) : d.IsCosocleProduct ω L := by
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := h
  exact (d.isCosocleProduct_iff_isProductOf ω L).mpr
    (Or.inl ⟨hd, π, hπ, m, τ, hτ, ⟨e.symm⟩⟩)

set_option maxHeartbeats 25000 in
private theorem isCosocleProduct_singleton
    (hOne : KPOneBlockProductFor hn hA K H c D ε)
    (U : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (ω : Subgroup.center ((K U.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (L : KPGenuineSmoothRep.{u, u} ((K U.val.degree).pointwiseMul (determinantTwist H c))
      (D U.val.degree).topology ε)
    (hL : IsKPSegmentHead hn hA K H c D ε U.val ω L)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (oneBlock U.val.degree U.val.degree_pos) (fun _ => K U.val.degree) H c)
      ((K U.val.degree).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      ((oneBlock U.val.degree U.val.degree_pos).leviEmbedding F))
    (hm : ∀ g, m.cochain g = 1) :
    let d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε U.val.degree :=
      { length := 1, segments := fun _ => U, degree_sum := by simp }
    d.IsCosocleProduct ω L := by
  intro d
  let _ : TopologicalSpace ((K U.val.degree).pointwiseMul (determinantTwist H c)).Extension :=
    (D U.val.degree).topology
  have hirr := U.head_isIrreducible ω L hL
  have hω := IsKPSegmentHead.hasCentralCharacter hn hA K H c D ε hL
  note_term hprod := KPOneBlockProductFor.isKPInducedProduct_self
    (K := K) (H := H) (c := c) (D := D) (ε := ε) (hn := hn) (hA := hA)
    hOne U.val.degree_pos m hm (z := L) hirr (ω₃ := ω) hω
  have hshape : oneBlock U.val.degree U.val.degree_pos = d.shape := rfl
  note_term hprod' := IsKPInducedProduct.of_shape_eq (K := K) (H := H) (c := c) (D := D)
    (ε := ε) (hn := hn) (hA := hA) hshape Nat.one_pos (π' := fun _ => L) HEq.rfl hprod
  have hChoice (i : Fin d.length) : (d.segments i).IsHeadRepresentation L := ⟨ω, hL⟩
  exact isCosocleProduct_of_inducedProduct d Nat.one_pos (fun _ => L) hChoice ω L hprod'

end Orderings

private theorem repLength_eq_of_genuine_iso
    {E : Type u} [Group E] [TopologicalSpace E]
    {A : Type u} [CommGroup A] (ι : A →* E) (ε : FaithfulCoefficientCharacter A)
    (X Y : GenuineSmoothRep.{u, u, u} ι ε) (h : Nonempty (X ≅ Y)) :
    repLength X.obj.representation = repLength Y.obj.representation := by
  obtain ⟨e⟩ := h
  exact repLength_congr (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e))

private theorem isQuotient_of_genuine_iso
    {E : Type u} [Group E] [TopologicalSpace E]
    {A : Type u} [CommGroup A] (ι : A →* E) (ε : FaithfulCoefficientCharacter A)
    (X Y Z : GenuineSmoothRep.{u, u, u} ι ε)
    (h : X.obj.IsQuotient Y.obj) (e : Nonempty (Y ≅ Z)) :
    X.obj.IsQuotient Z.obj := by
  obtain ⟨e⟩ := e
  exact h.trans_iso ((ObjectProperty.ι _).mapIso e)

private theorem isQuotient_of_isIrreducibleHead
    {E : Type u} [Group E] [TopologicalSpace E]
    (X P L : SmoothRep.{0, u, u} ℂ E) (hX : X.IsIrreducible)
    (hXP : X.IsQuotient P)
    (hL : IsIrreducibleHead P.representation L.representation) :
    X.IsQuotient L := by
  obtain ⟨q, hq⟩ := hXP
  obtain ⟨e⟩ := hL.nonempty_equiv_of_quotient hX (SmoothRep.hom q) hq
  exact (SmoothRep.isQuotient_self L).of_iso_left (SmoothRep.mkIso e.symm)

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
local notation "HeadChoice" => (KPCuspidalSegment.IsHeadRepresentation
  (hn := hn) (hA := hA) (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε))

set_option maxHeartbeats 45000 in
include hH hψ in
/-- A segment head is the ordered product along its singleton enumeration. -/
theorem KPMultisegmentOrdering.singleton_isCosocleProduct_hilbertFamily
    (hone : KPOneBlockProductStatement.{u})
    (U : Seg) (ω : Subgroup.center (Gₕ U.val.degree).Extension →* ℂˣ)
    (L : Rep U.val.degree) (hL : IsKPSegmentHead hn hA Kₕ H c D ε U.val ω L) :
    (KPMultisegmentOrdering.singleton H hn hA c hc ψ D ε U).IsCosocleProduct ω L := by
  let r := U.val.degree
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  let B := oneBlock r U.val.degree_pos
  obtain ⟨m, hm⟩ := kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ U.val.degree_pos B
  have hOne := kpOneBlockProductProperty_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hone
  note_term hprod := isCosocleProduct_singleton (K := Kₕ) (D := D) (hn := hn) (hA := hA)
    hOne U ω L hL m hm
  exact_conv hprod

set_option maxHeartbeats 45000 in
include hH hψ in
/-- A compatible character of a singleton enumeration gives a segment head
that realizes the singleton product for that character. -/
theorem KPMultisegmentOrdering.exists_singletonCosocle_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (U : Seg) {r : ℕ} (h : U.val.degree = r)
    (g : Ordering r) (hg : List.ofFn g.segments = [U])
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ) (hω : g.IsCompatible ω) :
    ∃ L : Rep U.val.degree, IsKPSegmentHead hn hA Kₕ H c D ε U.val
      (Eq.ndrec (motive := fun s => Subgroup.center (Gₕ s).Extension →* ℂˣ) ω h.symm) L ∧
      g.IsCosocleProduct ω (Eq.ndrec (motive := Rep) L h) := by
  subst r
  let r := U.val.degree
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hg' := KPMultisegmentOrdering.ext_of_ofFn_eq
    (d' := KPMultisegmentOrdering.singleton H hn hA c hc ψ D ε U) hg
  note_term hs := KPMultisegmentOrdering.exists_singletonSocle_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε hS hone U rfl g hg ω hω
  obtain ⟨Z, hZ, -⟩ := hs
  have hZ' : IsKPSegmentSocle hn hA Kₕ H c D ε U.val ω Z := by exact_conv hZ
  obtain ⟨m, τ, hτ, -⟩ := hZ'
  note_term hl := exists_kpSegmentHead_of_tensor hn hA Kₕ H c D ε U.val m ω
    (fun σ σ' hσ hσ' => by
      note_term hh := hS F n hζ hn hA H hH c hc ψ hψ D ε U.val U.property.1.1 U.property.1.2
        U.property.2 m ω σ σ' hσ hσ'
      note_term he := hh.2.imp fun _ h => h.1
      exact_conv he) τ hτ
  obtain ⟨L, hL⟩ := hl
  note_term hp := KPMultisegmentOrdering.singleton_isCosocleProduct_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε hone U ω L hL
  have hp' : g.IsCosocleProduct ω L := by
    rw [hg']
    exact_conv hp
  have hres : ∃ L : Rep r, IsKPSegmentHead hn hA Kₕ H c D ε U.val ω L ∧ g.IsCosocleProduct ω L :=
    ⟨L, hL, hp'⟩
  exact_conv hres

set_option maxHeartbeats 30000 in
include hH hψ in
/-- The product of two weakly linked segment heads has length two. -/
theorem KPMultisegmentOrdering.repLength_eq_two_of_isCosocleProduct_pair
    (htwo : KPTwoSegmentProductStatement.{u})
    (a b : Seg) (d : Ordering (a.val.degree + b.val.degree))
    (hdab : List.ofFn d.segments = [a, b]) (hab : a.IsWeaklyLinked b)
    (ω : Subgroup.center (Gₕ (a.val.degree + b.val.degree)).Extension →* ℂˣ)
    (P : Rep (a.val.degree + b.val.degree)) (hP : d.IsCosocleProduct ω P) :
    letI := (D (a.val.degree + b.val.degree)).topology
    repLength P.obj.representation = 2 := by
  let r := a.val.degree + b.val.degree
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hr : 0 < r := Nat.add_pos_left a.val.degree_pos _
  have hcoh := isCoherent_isHeadRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hP' : d.IsProductOf HeadChoice ω P := by exact_conv hP
  note_term ht := KPMultisegmentOrdering.IsProductOf.exists_pairTensor_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε (r := r) hr HeadChoice hcoh d a b hdab rfl ω P hP'
  obtain ⟨X₁, X₂, m, τ, ⟨ω₁, h₁⟩, ⟨ω₂, h₂⟩, hτ, he⟩ := ht
  have hh := htwo F n hζ hn hA H hH c hc ψ hψ D ε a b ω
  have hh₁ := hh.2 ω₁ ω₂ X₁ X₂ h₁ h₂ m τ hτ
  have hh₂ := hh₁.1 hab
  let C := BlockShape.ofPair a.val.degree b.val.degree a.val.degree_pos b.val.degree_pos
    (rfl : a.val.degree + b.val.degree = r)
  let Q : Rep r := (Ind C).obj τ
  have hPQ : Nonempty (P ≅ Q) := by exact_conv he
  have hlen : repLength Q.obj.representation = 2 := by exact_conv hh₂
  have hcongr := repLength_eq_of_genuine_iso (inl (Gₕ r)) ε P Q hPQ
  have hres := hcongr.trans hlen
  exact_conv hres

set_option maxHeartbeats 65000 in
include hH hψ in
/-- For a weakly preceding pair `a, b`, choose `E` weakly equivalent to `a`
with `E` preceding `b`. An irreducible quotient of the product of the
heads of `a, b` is a quotient of the head product at the same outer
character for the intersection followed by the union of the supports
of `E, b`, with the intersection omitted when empty. The degree-square
sum increases. -/
theorem KPMultisegmentOrdering.exists_largerWeight_of_isQuotient_of_pair
    (hS : KPSegmentSocleHeadStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    (a b : Seg) (d : Ordering (a.val.degree + b.val.degree))
    (hdab : List.ofFn d.segments = [a, b])
    (hab : a.WeaklyPrecedes b)
    (ω : Subgroup.center (Gₕ (a.val.degree + b.val.degree)).Extension →* ℂˣ)
    (P Y : Rep (a.val.degree + b.val.degree))
    (hP : d.IsCosocleProduct ω P)
    (hY : letI := (D (a.val.degree + b.val.degree)).topology; Y.obj.IsIrreducible)
    (hYP : letI := (D (a.val.degree + b.val.degree)).topology; Y.obj.IsQuotient P.obj) :
    ∃ g : Ordering (a.val.degree + b.val.degree), g.IsQuotientOfCosocleProduct ω Y ∧
      kpSegmentDegreeSquareSum [a, b] < kpSegmentDegreeSquareSum (List.ofFn g.segments) := by
  let r := a.val.degree + b.val.degree
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hr : 0 < r := Nat.add_pos_left a.val.degree_pos _
  have hcoh := isCoherent_isHeadRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hP' : d.IsProductOf HeadChoice ω P := by exact_conv hP
  note_term ht := KPMultisegmentOrdering.IsProductOf.exists_pairTensor_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε (r := r) hr HeadChoice hcoh d a b hdab rfl ω P hP'
  obtain ⟨X₁, X₂, m, τ, ⟨ω₁, h₁⟩, ⟨ω₂, h₂⟩, hτ, he⟩ := ht
  note_term hh := htwo F n hζ hn hA H hH c hc ψ hψ D ε a b ω
  note_term hpair := hh.2 ω₁ ω₂ X₁ X₂ h₁ h₂ m τ hτ
  let C := BlockShape.ofPair a.val.degree b.val.degree a.val.degree_pos b.val.degree_pos
    (rfl : a.val.degree + b.val.degree = r)
  let I : Rep r := (Ind C).obj τ
  have he' : Nonempty (P ≅ I) := by exact_conv he
  have hi := isQuotient_of_genuine_iso (inl (Gₕ r)) ε Y P I hYP he'
  have hcmp {s : ℕ} (hs : 0 < s) (B : BlockShape s) :=
    kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs B
  note_term hω := KPMultisegmentOrdering.IsCosocleProduct.isCompatible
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
  note_term hUnion := hpair.2.2 E hAE hEB U hU
  obtain ⟨hInter, hDis⟩ := hUnion
  rcases hJ with ⟨hdis, hUr⟩ | ⟨J, hJ, hJr⟩
  · note_term hDsj := hDis hdis
    obtain ⟨h, hHead⟩ := hDsj
    have hdeg : KPMultisegment.degree ([U] : KPMultisegment hn hA Kₕ H c D ε) = r := by
      simpa only [KPMultisegment.degree_coe, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero] using hUr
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
    note_term hL := KPMultisegmentOrdering.exists_singletonCosocle_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε hS hone U h g hg ω hωg
    obtain ⟨L, hL, hProd⟩ := hL
    let L' : Rep r := Eq.ndrec (motive := Rep) L h
    note_term hH' := hHead L hL
    have hHL : IsIrreducibleHead I.obj.representation L'.obj.representation := by exact_conv hH'
    have hYL := isQuotient_of_isIrreducibleHead Y.obj I.obj L'.obj hY hi hHL
    have hProd' : g.IsCosocleProduct ω L' := by exact_conv hProd
    refine ⟨g, ⟨L', hProd', hYL⟩, ?_⟩
    rw [hg]
    simpa [kpSegmentDegreeSquareSum] using kp_degreeSquareSum_lt_of_union (intersection := 0)
      hAU hBU (by simpa using hUr)
  · note_term hInt := hInter J hJ
    obtain ⟨h, hHead⟩ := hInt
    have hdeg : KPMultisegment.degree ([J, U] : KPMultisegment hn hA Kₕ H c D ε) = r := by
      simpa only [KPMultisegment.degree_coe, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, Nat.add_zero] using hJr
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
    note_term hQG := KPMultisegmentOrdering.exists_cosocleProduct_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε hS (r := r) hr g ω hωg
    obtain ⟨Q, hQ⟩ := hQG
    have hQ' : g.IsProductOf HeadChoice ω Q := by exact_conv hQ
    note_term ht' := KPMultisegmentOrdering.IsProductOf.exists_pairTensor_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε (r := r) hr HeadChoice hcoh g J U hg h ω Q hQ'
    obtain ⟨XJ, XU, m', τ', ⟨ωJ, hXJ⟩, ⟨ωU, hXU⟩, hτ', heQ⟩ := ht'
    let C' := BlockShape.ofPair J.val.degree U.val.degree J.val.degree_pos U.val.degree_pos h
    let I' : Rep r := (Ind C').obj τ'
    note_term hH' := hHead ωJ ωU XJ XU hXJ hXU m'
    have hHead' :
        ∀ σ : KPGenuineLeviSmoothRep.{u, u} (Gₕ r) (D r).topology ε C',
        IsGenuineMetaplecticTensorProduct C' n (Gₕ r) hn (D r) ε
          (fun i => Kₕ (C'.size i)) H c m' hA (fun i => D (C'.size i)) Nat.zero_lt_two
          (blockPairFamily (T := Rep) J.val.degree_pos U.val.degree_pos h XJ XU) ω σ →
        IsIrreducibleHead I.obj.representation ((Ind C').obj σ).obj.representation := by
      exact_conv hH'
    note_term hHI' := hHead' τ' hτ'
    have hYI' := isQuotient_of_isIrreducibleHead Y.obj I.obj I'.obj hY hi hHI'
    have heQ' : Nonempty (Q ≅ I') := by exact_conv heQ
    have hYQ := isQuotient_of_genuine_iso (inl (Gₕ r)) ε Y I' Q hYI'
      (heQ'.map Iso.symm)
    refine ⟨g, ⟨Q, hQ, hYQ⟩, ?_⟩
    rw [hg]
    have hw := kp_degreeSquareSum_lt_of_union (intersection := J.val.degree)
      hAU hBU ((Nat.add_comm _ _).trans hJr)
    simpa only [kpSegmentDegreeSquareSum, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, Nat.add_comm (U.val.degree ^ 2) (J.val.degree ^ 2)] using hw

end Langlands.KazhdanPatterson
