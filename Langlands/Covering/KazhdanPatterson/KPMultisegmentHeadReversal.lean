import Langlands.Covering.KazhdanPatterson.KPMultisegmentCosocleExchange
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCosocleMultiplicityOne
import Langlands.Covering.KazhdanPatterson.KPOppositeMultiplicityOneProof
import Langlands.Covering.KazhdanPatterson.KPProductMultiplicityOneProof
import Langlands.Covering.KazhdanPatterson.KPReversedProductProof
import Langlands.Representation.Category.SubquotientLengthTwo
import Langlands.Tactic.KernelApplication

/-! # Reversing an ordered product of segment heads -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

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

/-- The first weak class of each segment is absent from every later segment. -/
def KPMultisegmentOrdering.FirstClassesAvoidLaterMembers
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) : Prop :=
  ∀ i j : Fin d.length, i < j →
    ∀ t : ℕ, t < (d.segments j).val.length →
      (d.segments j).memberWeakClass t ≠ (d.segments i).memberWeakClass 0

/-- A head-product exchange realizes `Y` as a quotient of a product at
the same central character for the reversed ordering or for an ordering
of strictly larger degree-square sum. -/
def KPMultisegmentOrdering.HasCosocleExchange
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (Y : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε) :
    Prop :=
  KPMultisegmentOrdering.IsQuotientOfCosocleProduct (K := K) (D := D) d.reverse ω Y ∨
    ∃ g : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r,
      KPMultisegmentOrdering.IsQuotientOfCosocleProduct (K := K) (D := D) g ω Y ∧
      kpSegmentDegreeSquareSum (List.ofFn d.segments) < kpSegmentDegreeSquareSum (List.ofFn g.segments)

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

private abbrev HilbertSegment := KPCuspidalSegment.{u, u} hn hA Kₕ H c D ε
private abbrev HilbertOrdering (r : ℕ) := KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r
private abbrev HilbertRep (r : ℕ) := KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε

local notation "Seg" => (HilbertSegment H hn hA c hc ψ D ε)
local notation "Ordering" => (HilbertOrdering H hn hA c hc ψ D ε)
local notation "Rep" => (HilbertRep H hn hA c hc ψ D ε)
local notation "Ind" => (fun {s : ℕ} (C : BlockShape s) => kpNormalizedInduction (Gₕ s) (D s) hn ε C)
local notation "WeakClass" => (KPWeakClass hn Kₕ H c D ε)

set_option maxHeartbeats 60000 in
include hH hψ in
private theorem jacquetTailAvoids_of_segmentHeads
    (hone : KPOneBlockProductStatement.{u}) {r : ℕ} (d : Ordering r)
    (hsep : d.FirstClassesAvoidLaterMembers)
    (π : ∀ i : Fin d.length, Rep (d.shape.size i))
    (hπ : ∀ i, (d.segments i).IsHeadRepresentation (π i))
    (i : Fin d.length) (T : Fin d.length → Multiset WeakClass)
    (hT : ∀ j, i < j → IsKPWeakCuspidalSupport hn hA Kₕ H c D ε (π j) (T j)) :
    KPJacquetTailAvoids hn hA Kₕ H c D ε (π i) (∑ j ∈ Finset.univ.filter (i < ·), T j) := by
  let e (j : Fin d.length) := KPMultisegmentOrdering.singleton H hn hA c hc ψ D ε (d.segments j)
  have hcl (j : Fin d.length) : (e j).HasCommonFirstClass ((d.segments j).memberWeakClass 0) :=
    fun _ => rfl
  choose ω hω using hπ
  have hprod (j : Fin d.length) : (e j).IsCosocleProduct (ω j) (π j) := by
    note_term hp := KPMultisegmentOrdering.singleton_isCosocleProduct_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε hone (d.segments j) (ω j) (π j) (hω j)
    exact_conv hp
  have hirr (j : Fin d.length) : letI := (D (d.shape.size j)).topology; (π j).obj.IsIrreducible :=
    (d.segments j).head_isIrreducible (ω j) (π j) (hω j)
  have hnot : (d.segments i).memberWeakClass 0 ∉ ∑ j ∈ Finset.univ.filter (i < ·), T j := by
    intro hmem
    obtain ⟨j, hj, hjmem⟩ := Multiset.mem_sum.mp hmem
    have hij := (Finset.mem_filter.mp hj).2
    note_term hs := KPMultisegmentOrdering.isKPWeakCuspidalSupport_eq_cuspidalWord_head_hilbertFamily
      hζ H hH hn hA c hc ψ hψ D ε (d.shape.positive j) (e j) ((d.segments j).memberWeakClass 0)
      (hcl j) (ω j) (π j) (hprod j) (hirr j) (hT j hij)
    rw [hs] at hjmem
    have hjword := Multiset.mem_coe.mp hjmem
    note_term hword := KPMultisegmentOrdering.cuspidalWord_eq_flatten (e j)
    obtain ⟨w, hw, hmemw⟩ := List.mem_flatten.mp (hword ▸ hjword)
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hw
    obtain ⟨t, ht⟩ := List.mem_ofFn.mp hmemw
    exact hsep i j hij t.val t.isLt ht
  note_term htail := KPMultisegmentOrdering.kpJacquetTailAvoids_of_hasCommonFirstClass_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε (d.shape.positive i) (e i) ((d.segments i).memberWeakClass 0)
    (hcl i) (ω i) (π i) (hprod i) (hirr i) hnot
  exact_conv htail

set_option maxHeartbeats 100000 in
include hH hψ in
/-- Under first-class separation, an irreducible subrepresentation of an
ordered product of segment heads is a quotient of a product of the reversed
sequence at the same central character. -/
theorem KPMultisegmentOrdering.isQuotientOfCosocleProduct_reverse_of_isSubrepresentation
    (hone : KPOneBlockProductStatement.{u}) {r : ℕ} (hr : 0 < r)
    (d : Ordering r) (hsep : d.FirstClassesAvoidLaterMembers)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (P Y : Rep r) (hP : d.IsCosocleProduct ω P)
    (hY : letI := (D r).topology; Y.obj.IsIrreducible)
    (hYP : letI := (D r).topology; Y.obj.IsSubrepresentation P.obj) :
    KPMultisegmentOrdering.IsQuotientOfCosocleProduct (K := Kₕ) (D := D) d.reverse ω Y := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hP' : d.IsProductOf KPCuspidalSegment.IsHeadRepresentation ω P := by exact_conv hP
  note_term hd' := KPMultisegmentOrdering.IsProductOf.exists_of_pos hr hP'
  obtain ⟨hd, π, hπ, m, τ, hτ, ⟨eP⟩⟩ := hd'
  let B := d.shape
  have hirr (i : Fin B.length) : letI := (D (B.size i)).topology; (π i).obj.IsIrreducible :=
    (d.segments i).head_isIrreducible (hπ i).choose (π i) (hπ i).choose_spec
  let π' : ∀ i : Fin B.reverse.length, Rep (B.reverse.size i) := fun i => π i.rev
  have hirr' (i : Fin B.reverse.length) :
      letI := (D (B.reverse.size i)).topology; (π' i).obj.IsIrreducible := hirr i.rev
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  let m₀ := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr B
  let m' := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr B.reverse
  note_term hv := kpTensor_centralCharacter_values (K := Kₕ) (D := D) (hn := hn) (hA := hA)
    B hd hr m₀ (fun _ => rfl) hskew hrad htorus π hirr m ω τ hτ
  let value (a : Fˣ) (i : Fin B.length) : ℂ :=
    kpScalarPowerValue (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε)
      (s := B.size i) (π i) a
  have hprod (a : Fˣ) : (∏ i : Fin B.length, value a i) = ∏ i : Fin B.length, value a i.rev :=
    (Equiv.prod_comp (Fin.revPerm : Fin B.length ≃ Fin B.length) (value a)).symm
  note_term hrev := exists_kpTensor_of_centralCharacter_values
    (K := Kₕ) (D := D) (hn := hn) (hA := hA) B.reverse hd hr m' (fun _ => rfl)
    hskew hrad htorus π' hirr' m' ω ⟨hv.1, fun a => (hv.2 a).trans (hprod a)⟩
  obtain ⟨τ', hτ'⟩ := hrev
  note_term hreversal := kpReversedProduct F n hζ hn hA H hH c hc ψ hψ D ε r B hd
    π hirr m m' ω τ τ' hτ hτ'
  obtain ⟨-, ⟨eRev⟩⟩ := hreversal
  have hdiag (M : Fin B.length → Fin B.length → Multiset WeakClass)
      (hM : IsKPSupportMatrix hn hA Kₕ H c D ε B π M) :
      ∀ i j, i ≠ j → M i j = 0 :=
    hM.eq_zero_of_ne
      (jacquetTailAvoids_of_segmentHeads hζ H hH hn hA c hc ψ hψ D ε hone d hsep π hπ)
  note_term hm := kpJacquetInductionSupportCriterion F n hζ hn hA H hH c hc ψ hψ D ε
    r B hd π hirr m ω τ hτ hdiag
  let I := (Ind B).obj τ
  let Ibar := (kpOppositeNormalizedInduction (Gₕ r) (D r) hn ε B).obj τ
  have hYI : Y.obj.IsSubrepresentation I.obj := by
    exact hYP.of_iso_right ((ObjectProperty.ι _).mapIso eP)
  note_term hq := (kpInductionSocleCosocleOfJacquetMultiplicityOne
    F r n (Gₕ r) (D r) hn ε B τ hτ.1).2 hm.2
  obtain ⟨X, hXirr, ⟨q, hq⟩, -, -⟩ := hq
  let Xg : Rep r :=
    ⟨X, GenuineSmoothRep.property_of_surjective (inl (Gₕ r)) ε q hq Ibar.property⟩
  have hXbar : Xg.obj.IsQuotient Ibar.obj := ⟨q, hq⟩
  note_term hcomp := kpOppositeQuotientSubrepresentation F r n (Gₕ r) (D r) hn ε B τ
    hτ.1 hm.1 hm.2 Xg Y hXirr hY hXbar hYI
  obtain ⟨e⟩ := hcomp
  have hYbar : Y.obj.IsQuotient Ibar.obj := hXbar.of_iso_left ((ObjectProperty.ι _).mapIso e)
  let P' : Rep r := (Ind B.reverse).obj τ'
  have hP'rev : d.reverse.IsProductOf KPCuspidalSegment.IsHeadRepresentation ω P' :=
    Or.inl ⟨hd, π', (fun i => hπ i.rev), m', τ', hτ', ⟨Iso.refl _⟩⟩
  have hP'head : d.reverse.IsCosocleProduct ω P' := by exact_conv hP'rev
  exact ⟨P', hP'head, hYbar.trans_iso ((ObjectProperty.ι _).mapIso eRev.symm)⟩

set_option maxHeartbeats 30000 in
include hH hψ in
private theorem firstClassesAvoidLaterMembers_of_weaklyPrecedes
    {r : ℕ} (a b : Seg) (d : Ordering r) (hdab : List.ofFn d.segments = [a, b])
    (hab : a.WeaklyPrecedes b) : d.FirstClassesAvoidLaterMembers := by
  have hlen : d.length = 2 := by simpa using congrArg List.length hdab
  have h₀ : 0 < d.length := by omega
  have h₁ : 1 < d.length := by omega
  have ha : d.segments ⟨0, h₀⟩ = a :=
    (List.getElem_ofFn (by rw [List.length_ofFn]; omega)).symm.trans
      (List.getElem_of_eq hdab (by rw [List.length_ofFn]; omega))
  have hb : d.segments ⟨1, h₁⟩ = b :=
    (List.getElem_ofFn (by rw [List.length_ofFn]; omega)).symm.trans
      (List.getElem_of_eq hdab (by rw [List.length_ofFn]; omega))
  intro i j hij t _ heq
  have hi : i = ⟨0, h₀⟩ := Fin.ext (by show (i : ℕ) = 0; omega)
  have hj : j = ⟨1, h₁⟩ := Fin.ext (by show (j : ℕ) = 1; omega)
  have he₀ := (congrArg d.segments hi).trans ha
  have he₁ := (congrArg d.segments hj).trans hb
  have ht : b.memberWeakClass t = a.memberWeakClass 0 := by simpa only [he₀, he₁] using heq
  obtain ⟨v, hv⟩ := exists_scalar_abs_lt_one (F := F)
  note_term hExp := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε
  note_term hlt := segmentFirstMemberNorm_lt_of_weaklyPrecedes hExp v hv hab
  note_term hfirst := KPCuspidalSegment.firstWeakClass_eq_of_memberWeakClass_eq v hv ht hlt.le
  note_term hsame := KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq hfirst v
  exact hlt.ne hsame

set_option maxHeartbeats 60000 in
include hH hψ in
/-- An irreducible subquotient of a weakly preceding pair of segment heads
has a head-product exchange at the same central character. -/
theorem KPMultisegmentOrdering.hasCosocleExchange_of_weaklyPrecedes_pair
    (hS : KPSegmentSocleHeadStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u}) {r : ℕ}
    (a b : Seg) (d : Ordering r) (hdab : List.ofFn d.segments = [a, b])
    (hab : a.WeaklyPrecedes b)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (P Y : Rep r) (hP : d.IsCosocleProduct ω P)
    (hY : letI := (D r).topology; Y.obj.IsIrreducible)
    (hYP : letI := (D r).topology; Y.obj.IsSubquotient P.obj) :
    KPMultisegmentOrdering.HasCosocleExchange (K := Kₕ) (D := D) d ω Y := by
  have hdeg : a.val.degree + b.val.degree = r := by
    simpa only [KPMultisegmentOrdering.multisegment, hdab, KPMultisegment.degree_coe,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using d.multisegment_degree
  subst r
  let r := a.val.degree + b.val.degree
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hr : 0 < r := Nat.add_pos_left a.val.degree_pos _
  note_term hlen := KPMultisegmentOrdering.repLength_eq_two_of_isCosocleProduct_pair
    hζ H hH hn hA c hc ψ hψ D ε htwo a b d hdab hab.isWeaklyLinked ω P hP
  have hlen' : repLength P.obj.representation ≤ 2 := le_of_eq hlen
  note_term hcases := SmoothRep.isSubrepresentation_or_isQuotient_of_isSubquotient
    (A := P.obj) (B := Y.obj) hY hYP hlen'
  rcases hcases with hsub | hquot
  · note_term hsep := firstClassesAvoidLaterMembers_of_weaklyPrecedes
      hζ H hH hn hA c hc ψ hψ D ε a b d hdab hab
    note_term he := KPMultisegmentOrdering.isQuotientOfCosocleProduct_reverse_of_isSubrepresentation
      hζ H hH hn hA c hc ψ hψ D ε hone hr d hsep ω P Y hP hY hsub
    exact Or.inl he
  · note_term he := KPMultisegmentOrdering.exists_largerWeight_of_isQuotient_of_pair
      hζ H hH hn hA c hc ψ hψ D ε hS hone htwo a b d hdab hab ω P Y hP hY hquot
    obtain ⟨g, hg, hw⟩ := he
    exact Or.inr ⟨g, hg, by simpa only [hdab] using hw⟩

end Langlands.KazhdanPatterson
