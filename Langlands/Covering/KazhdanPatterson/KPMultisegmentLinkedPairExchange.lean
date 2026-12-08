import Langlands.Covering.KazhdanPatterson.KPMultisegmentQuotientExchange
import Langlands.Covering.KazhdanPatterson.KPMultisegmentSocleExchange

/-! # Exchange for irreducible constituents of linked pairs -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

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

/-- A socle-product exchange embeds `Y` in a product for the reversed ordering
or in a product for an ordering of strictly larger degree-square sum. Both
products have the prescribed central character `ω`. -/
def KPMultisegmentOrdering.HasSocleExchange
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (Y : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε) :
    Prop :=
  d.reverse.IsSubrepresentationOfSocleProduct ω Y ∨
    ∃ g : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r,
      g.IsSubrepresentationOfSocleProduct ω Y ∧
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

set_option maxHeartbeats 30000 in
include hH hψ in
private theorem lastClassesAvoidLaterMembers_reverse_of_weaklyPrecedes
    {r : ℕ} (a b : Seg) (d : Ordering r) (hdab : List.ofFn d.segments = [a, b])
    (hab : a.WeaklyPrecedes b) : d.reverse.LastClassesAvoidLaterMembers := by
  have hl : List.ofFn d.reverse.segments = [b, a] := by
    simp [KPMultisegmentOrdering.ofFn_reverse, hdab]
  have hn₂ : d.reverse.length = 2 := by simpa using congrArg List.length hl
  have h₀ : 0 < d.reverse.length := by omega
  have h₁ : 1 < d.reverse.length := by omega
  have hb : d.reverse.segments ⟨0, h₀⟩ = b :=
    (List.getElem_ofFn (by rw [List.length_ofFn]; omega)).symm.trans
      (List.getElem_of_eq hl (by rw [List.length_ofFn]; omega))
  have ha : d.reverse.segments ⟨1, h₁⟩ = a :=
    (List.getElem_ofFn (by rw [List.length_ofFn]; omega)).symm.trans
      (List.getElem_of_eq hl (by rw [List.length_ofFn]; omega))
  intro i j hij t ht hEq
  have hi : i = ⟨0, h₀⟩ := Fin.ext (by show (i : ℕ) = 0; omega)
  have hj : j = ⟨1, h₁⟩ := Fin.ext (by show (j : ℕ) = 1; omega)
  have he₀ := (congrArg d.reverse.segments hi).trans hb
  have he₁ := (congrArg d.reverse.segments hj).trans ha
  have ht' : t < a.val.length := by simpa only [he₁] using ht
  have hEq' : a.memberWeakClass t = b.lastWeakClass := by simpa only [he₀, he₁] using hEq
  obtain ⟨v, hv⟩ := exists_scalar_abs_lt_one (F := F)
  note_term hExp := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε
  note_term hnorm := segmentLastMemberNorm_lt_of_weaklyPrecedes hExp v hv hab
  note_term hlast := KPCuspidalSegment.lastWeakClass_eq_of_memberWeakClass_eq v hv ht' hEq' hnorm.le
  note_term hsame := KPCuspidalSegment.norm_memberScalarValue_eq_of_memberWeakClass_eq hlast v
  exact hnorm.ne hsame.symm

set_option maxHeartbeats 60000 in
include hH hψ in
/-- An irreducible constituent of a weakly preceding pair of segment socles
has a socle-product exchange at the same central character. -/
theorem KPMultisegmentOrdering.hasSocleExchange_of_weaklyPrecedes_pair
    (hS : KPSegmentSocleHeadStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u}) {r : ℕ}
    (a b : Seg) (d : Ordering r) (hdab : List.ofFn d.segments = [a, b])
    (hab : a.WeaklyPrecedes b)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (Y : Rep r) (hY : letI := (D r).topology; Y.obj.IsIrreducible)
    (hYP : KPMultisegmentOrdering.IsSubquotientOfSocleProduct (K := Kₕ) (D' := D) d ω Y) :
    KPMultisegmentOrdering.HasSocleExchange (K := Kₕ) (D := D) d ω Y := by
  have hdeg : a.val.degree + b.val.degree = r := by
    simpa only [KPMultisegmentOrdering.multisegment, hdab, KPMultisegment.degree_coe,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using d.multisegment_degree
  subst r
  let r := a.val.degree + b.val.degree
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hr : 0 < r := Nat.add_pos_left a.val.degree_pos _
  obtain ⟨P, hP, hsub⟩ := hYP
  note_term hlen := KPMultisegmentOrdering.repLength_eq_two_of_isSocleProduct_pair
    hζ H hH hn hA c hc ψ hψ D ε htwo a b d hdab hab.isWeaklyLinked ω P hP
  have hlen' : repLength P.obj.representation ≤ 2 := by
    exact le_of_eq hlen
  note_term hcases := SmoothRep.isSubrepresentation_or_isQuotient_of_isSubquotient
    (A := P.obj) (B := Y.obj) hY hsub hlen'
  rcases hcases with hsub' | hquot
  · note_term he := KPMultisegmentOrdering.exists_largerWeight_of_isSubrepresentation_of_pair
      hζ H hH hn hA c hc ψ hψ D ε hS hone htwo a b d hdab hab ω P Y hP hY hsub'
    obtain ⟨g, hg, hw⟩ := he
    exact Or.inr ⟨g, hg, by simpa only [hdab] using hw⟩
  · note_term hsep := lastClassesAvoidLaterMembers_reverse_of_weaklyPrecedes
      hζ H hH hn hA c hc ψ hψ D ε a b d hdab hab
    note_term he := KPMultisegmentOrdering.isSubrepresentationOfSocleProduct_reverse_of_isQuotient
      hζ H hH hn hA c hc ψ hψ D ε hone hr d hsep ω P Y hP hY hquot
    exact Or.inl he

end Langlands.KazhdanPatterson
