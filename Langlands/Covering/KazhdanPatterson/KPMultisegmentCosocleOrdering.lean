import Langlands.Covering.KazhdanPatterson.KPMultisegmentCosocleProductFactors
import Langlands.Covering.KazhdanPatterson.KPMultisegmentHeadReversal

/-! # Ordering genuine segment head products with a given quotient -/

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

/-- The list of segments admits an enumeration whose ordered product of
segment heads at `ω` has `X` as a quotient. -/
def KPMultisegmentOrdering.IsCosocleQuotientList
    (l : List (KPCuspidalSegment.{u, u} hn hA K H c D ε))
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c)) (D r).topology ε) :
    Prop :=
  ∃ d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r,
    List.ofFn d.segments = l ∧ d.IsQuotientOfCosocleProduct ω X

end Orderings

private theorem isIrreducible_of_genuine_iso
    {E : Type u} [Group E] [TopologicalSpace E]
    {A : Type u} [CommGroup A] (ι : A →* E) (ε : FaithfulCoefficientCharacter A)
    (X Y : GenuineSmoothRep.{u, u, u} ι ε)
    (hX : X.obj.IsIrreducible) (e : Nonempty (X ≅ Y)) :
    Y.obj.IsIrreducible := by
  obtain ⟨e⟩ := e
  exact SmoothRep.isIrreducible_of_iso ((ObjectProperty.ι _).mapIso e) hX

private theorem isQuotient_of_genuine_iso
    {E : Type u} [Group E] [TopologicalSpace E]
    {A : Type u} [CommGroup A] (ι : A →* E) (ε : FaithfulCoefficientCharacter A)
    (X Y Z : GenuineSmoothRep.{u, u, u} ι ε)
    (h : X.obj.IsQuotient Y.obj) (e : Nonempty (Y ≅ Z)) :
    X.obj.IsQuotient Z.obj := by
  obtain ⟨e⟩ := e
  exact h.trans_iso ((ObjectProperty.ι _).mapIso e)

private theorem isQuotient_of_irreducible_subquotient
    {E : Type u} [Group E] [TopologicalSpace E]
    (X P : SmoothRep.{0, u, u} ℂ E) (hX : X.IsIrreducible) (hP : P.IsIrreducible)
    (h : X.IsSubquotient P) : X.IsQuotient P := by
  obtain ⟨e⟩ := SmoothRep.nonempty_iso_of_isSubquotient_of_isIrreducible hP hX h
  exact (SmoothRep.isQuotient_self P).of_iso_left e.symm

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
local notation "HeadChoice" => (KPCuspidalSegment.IsHeadRepresentation
  (hn := hn) (hA := hA) (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε))
local notation "Admits" => (KPMultisegmentOrdering.IsCosocleQuotientList
  (hn := hn) (hA := hA) (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε))

set_option maxHeartbeats 45000 in
include hH hψ in
private theorem isIrreducible_of_singletonCosocleProduct
    (hS : KPSegmentSocleHeadStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    {r : ℕ} (a : Seg) (d : Ordering r) (hd : List.ofFn d.segments = [a])
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ) (P : Rep r) (hP : d.IsCosocleProduct ω P) :
    letI := (D r).topology
    P.obj.IsIrreducible := by
  have he : a.val.degree = r := by
    simpa only [KPMultisegmentOrdering.multisegment, hd, KPMultisegment.degree_coe,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] using d.multisegment_degree
  subst r
  let r := a.val.degree
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hcmp {s : ℕ} (hs : 0 < s) (C : BlockShape s) :=
    kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs C
  have hcoh := isCoherent_isHeadRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
  have hskew := kpHilbertPairing_skew hζ H hH
  have hrad := kpHilbertPairing_radical hζ H hH
  have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
  note_term hω := KPMultisegmentOrdering.IsCosocleProduct.isCompatible
    (K := Kₕ) (D := D) (ε := ε) (hn := hn) (hA := hA)
    hcmp hskew hrad htorus a.val.degree_pos hP
  note_term hz := KPMultisegmentOrdering.exists_singletonCosocle_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε hS hone a (r := r) rfl d hd ω hω
  obtain ⟨Z, hZ, hZP⟩ := hz
  have hZ' : IsKPSegmentHead hn hA Kₕ H c D ε a.val ω Z := by exact_conv hZ
  have hZP' : d.IsProductOf HeadChoice ω Z := by exact_conv hZP
  have hP' : d.IsProductOf HeadChoice ω P := by exact_conv hP
  note_term hIso := KPMultisegmentOrdering.IsProductOf.nonempty_iso
    hcoh hskew hrad htorus a.val.degree_pos hZP' hP'
  note_term hi := a.head_isIrreducible ω Z hZ'
  exact isIrreducible_of_genuine_iso (inl (Gₕ r)) ε Z P hi hIso

set_option maxHeartbeats 100000 in
include hH hψ in
/-- Isolate a weakly preceding pair in an ordered head product with quotient `X`.
Exchanging the pair gives another such product, with the pair reversed
or replaced by segments with larger sum of squared degrees. -/
theorem KPMultisegmentOrdering.isCosocleQuotientList_adjacent_exchange
    (hS : KPSegmentSocleHeadStatement.{u}) (hassoc : KPProductAssociativityStatement.{u})
    (hone : KPOneBlockProductStatement.{u}) (htwo : KPTwoSegmentProductStatement.{u})
    (hfac : KPProductConstituentFactorsStatement.{u}) {r : ℕ} (hr : 0 < r)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ) (X : Rep r)
    (hX : letI := (D r).topology; X.obj.IsIrreducible)
    (s t : List Seg) (a b : Seg) (hab : a.WeaklyPrecedes b)
    (hl : Admits (s ++ a :: b :: t) ω X) :
    Admits (s ++ b :: a :: t) ω X ∨
      ∃ w : List Seg, Admits (s ++ w ++ t) ω X ∧
        kpSegmentDegreeSquareSum [a, b] < kpSegmentDegreeSquareSum w := by
  classical
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  obtain ⟨d, hd, Q, hQ, hXQ⟩ := hl
  note_term hgroup := KPMultisegmentOrdering.exists_flatten_with_adjacent_group d s t a b hd
  obtain ⟨C, e, j, hflat, hj, hsingle, hlist⟩ := hgroup
  have hQ' : (KPMultisegmentOrdering.flatten C e).IsCosocleProduct ω Q := by
    rw [hflat]
    exact hQ
  let mC := kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hr C
  note_term hfactor := KPMultisegmentOrdering.exists_factors_of_isQuotient_hilbertFamily
    hζ H hH hn hA c hc ψ hψ D ε hfac hr C e ω Q hQ' X hX hXQ mC
  obtain ⟨Y, τ, hY, hτ, hXI⟩ := hfactor
  simp only [KPMultisegmentOrdering.IsCosocleBlockFactor] at hY
  choose ωS P hP hY using hY
  have hYirr (i : Fin C.length) : letI := (D (C.size i)).topology; (Y i).obj.IsIrreducible :=
    (hY i).1
  have hother (i : Fin C.length) (hi : i ≠ j) :
      (e i).IsQuotientOfCosocleProduct (ωS i) (Y i) := by
    let _ : TopologicalSpace (Gₕ (C.size i)).Extension := (D (C.size i)).topology
    obtain ⟨a', ha'⟩ := hsingle i hi
    note_term hPi := isIrreducible_of_singletonCosocleProduct
      hζ H hH hn hA c hc ψ hψ D ε hS hone a' (e i) ha' (ωS i) (P i) (hP i)
    note_term hi' := isQuotient_of_irreducible_subquotient
      (Y i).obj (P i).obj (hYirr i) hPi (hY i).2
    exact ⟨P i, hP i, hi'⟩
  have hjoin (g : Ordering (C.size j)) (hg : g.IsQuotientOfCosocleProduct (ωS j) (Y j)) :
      Admits (s ++ List.ofFn g.segments ++ t) ω X := by
    let e' := Function.update e j g
    have hg' (i : Fin C.length) : (e' i).IsQuotientOfCosocleProduct (ωS i) (Y i) := by
      by_cases hi : i = j
      · subst i
        simpa only [e', Function.update_self] using hg
      · simpa only [e', Function.update_of_ne hi] using hother i hi
    choose P' hP' hYP' using hg'
    note_term hprod :=
      KPMultisegmentOrdering.exists_isCosocleProduct_flatten_of_isQuotient_hilbertFamily
        hζ H hH hn hA c hc ψ hψ D ε hassoc hr C e' Y hYirr ωS P' hP' hYP' mC ω τ hτ
    obtain ⟨V, hV, hIV⟩ := hprod
    obtain ⟨f, hf⟩ := hXI
    obtain ⟨q, hq⟩ := hIV
    refine ⟨KPMultisegmentOrdering.flatten C e', hlist g, V, hV, q ≫ f, ?_⟩
    rw [SmoothRep.hom_comp]
    exact hf.comp hq
  note_term hex := KPMultisegmentOrdering.hasCosocleExchange_of_weaklyPrecedes_pair
    hζ H hH hn hA c hc ψ hψ D ε hS hone htwo a b (e j) hj hab (ωS j) (P j) (Y j)
    (hP j) (hYirr j) (hY j).2
  rcases hex with hrev | ⟨g, hg, hw⟩
  · have hl' : List.ofFn (e j).reverse.segments = [b, a] := by
      simp [KPMultisegmentOrdering.ofFn_reverse, hj]
    have hrev' := hjoin (e j).reverse hrev
    rw [hl'] at hrev'
    exact Or.inl (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrev')
  · exact Or.inr ⟨List.ofFn g.segments, hjoin g hg, by simpa only [hj] using hw⟩

set_option maxHeartbeats 100000 in
include hH hψ in
/-- An irreducible quotient of a product of segment heads is also a quotient
of a precedence-ordered head product for the same central character. -/
theorem KPMultisegmentOrdering.exists_precedenceOrdered_of_isQuotientOfCosocleProduct
    (hS : KPSegmentSocleHeadStatement.{u}) (hassoc : KPProductAssociativityStatement.{u})
    (hone : KPOneBlockProductStatement.{u}) (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u}) (hfac : KPProductConstituentFactorsStatement.{u})
    {r : ℕ} (hr : 0 < r) (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (X : Rep r) (hX : letI := (D r).topology; X.obj.IsIrreducible)
    (d₀ : Ordering r) (h₀ : d₀.IsQuotientOfCosocleProduct ω X) :
    ∃ d : Ordering r, d.IsPrecedenceOrdered ∧ d.IsQuotientOfCosocleProduct ω X := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  let P (l : List Seg) : Prop := Admits l ω X
  have hP : ∃ l, P l := ⟨List.ofFn d₀.segments, d₀, rfl, h₀⟩
  have hRank (l : List Seg) (hl : P l) : (l.map fun a => a.val.degree).sum = r := by
    obtain ⟨d, hd, -⟩ := hl
    simpa only [KPMultisegmentOrdering.multisegment, hd, KPMultisegment.degree_coe]
      using d.multisegment_degree
  obtain ⟨v, hv⟩ := exists_scalar_abs_lt_one (F := F)
  let key (a : Seg) := -(segmentLastMemberNorm v a)
  have hExp := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε
  have hkey (a b : Seg) (hab : a.WeaklyPrecedes b) : key a < key b :=
    neg_lt_neg (segmentLastMemberNorm_lt_of_weaklyPrecedes hExp v hv hab)
  have hSwap (s t : List Seg) (a b : Seg) (hab : ¬ a.WeaklyPrecedes b)
      (hba : ¬ b.WeaklyPrecedes a) (hl : P (s ++ a :: b :: t)) : P (s ++ b :: a :: t) := by
    obtain ⟨d, hd, V, hV, hXV⟩ := hl
    have hUnique : KPReducibilityExponentUnique hn hA Kₕ H c D ε :=
      kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε
    have hlink : ¬ a.IsWeaklyLinked b :=
      fun h => (h.weaklyPrecedes_or_weaklyPrecedes hUnique).elim hab hba
    have hcmp {s : ℕ} (hs : 0 < s) (C : BlockShape s) :=
      kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ hs C
    have hskew := kpHilbertPairing_skew hζ H hH
    have hrad := kpHilbertPairing_radical hζ H hH
    have htorus := kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ
    have hcoh := isCoherent_isHeadRepresentation_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε
    have hassoc' := kpProductAssociativityProperty_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hassoc
    have hone' := kpOneBlockProductProperty_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hone
    have hcomm' := kpProductCommutationProperty_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε hcomm
    have hpair := hasIrreducibleUnlinkedPairs_head_hilbertFamily hζ H hH hn hA c hc ψ hψ D ε htwo
    have hV' : d.IsProductOf HeadChoice ω V := by exact_conv hV
    note_term hr' := KPMultisegmentOrdering.IsProductOf.exists_swap
      hcoh hassoc' hone' hcomm' hpair hcmp hskew hrad htorus hr s t a b hd hlink hV'
    obtain ⟨d', V', hd', hV', hIso⟩ := hr'
    have hV'' : d'.IsCosocleProduct ω V' := by exact_conv hV'
    exact ⟨d', hd', V', hV'', isQuotient_of_genuine_iso (inl (Gₕ r)) ε X V V' hXV hIso⟩
  note_term hReplace := KPMultisegmentOrdering.isCosocleQuotientList_adjacent_exchange
    hζ H hH hn hA c hc ψ hψ D ε hS hassoc hone htwo hfac hr ω X hX
  note_term hOrd := KPMultisegmentOrdering.exists_ordered_of_local_replacements
    P hP hRank key hkey hSwap hReplace
  obtain ⟨l, ⟨d, hd, hXd⟩, hordered⟩ := hOrd
  have hpairwise := ((KPMultisegmentOrdering.ofList l).isPrecedenceOrdered_iff_pairwise).mp hordered
  exact ⟨d, d.isPrecedenceOrdered_iff_pairwise.mpr
    (by simpa only [hd, KPMultisegmentOrdering.ofList, List.ofFn_get] using hpairwise), hXd⟩

end Langlands.KazhdanPatterson
