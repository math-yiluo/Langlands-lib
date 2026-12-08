import Langlands.Covering.KazhdanPatterson.KPMultisegmentUnlinkedReversal
import Langlands.Covering.KazhdanPatterson.KPReverseQuotientProducts

/-! # Regrouping an unlinked multisegment product in both orders -/

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)
local notation "𝓡" s:max => KPGenuineSmoothRep (𝒢 s) (LocalSplitData.topology (D s)) ε
local notation "Ordering" s:max => KPMultisegmentOrdering hn hA K H c D ε s

namespace KPMultisegmentOrdering

/-- Concatenate two enumerations of positive degree. -/
def append {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = r)
    (d₁ : Ordering a) (d₂ : Ordering b) : Ordering r :=
  flatten (BlockShape.ofPair a b ha hb h) (blockPairFamily (T := fun s => Ordering s) ha hb h d₁ d₂)

/-- The concatenated enumeration has the appended list of segments. -/
theorem ofFn_append {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = r)
    (d₁ : Ordering a) (d₂ : Ordering b) :
    List.ofFn (append ha hb h d₁ d₂).segments =
      List.ofFn d₁.segments ++ List.ofFn d₂.segments := by
  rw [append, ofFn_flatten]
  change (List.ofFn fun i : Fin 2 =>
    List.ofFn (blockPairFamily ha hb h d₁ d₂ i).segments).flatten = _
  rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  simp

private theorem reverse_flatten_lists {α : Type*} (l : List (List α)) :
    l.flatten.reverse = (l.reverse.map List.reverse).flatten := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.reverse_cons, List.flatten_append, List.reverse_append, ih]

private theorem ofFn_comp_rev {α : Type*} {k : ℕ} (f : Fin k → α) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  simp only [List.ofFn_eq_map, ← List.map_reverse, List.finRange_reverse, List.map_map]
  rfl

/-- Reversing a concatenation reverses the order of its groups and the order within each
group. -/
theorem reverse_flatten {r : ℕ} (C : BlockShape r)
    (d : ∀ i : Fin C.length, Ordering (C.size i)) :
    (flatten C d).reverse = flatten C.reverse (fun i => (d i.rev).reverse) := by
  apply ext_of_ofFn_eq
  let f (i : Fin C.length) := List.ofFn (d i).segments
  let g (i : Fin C.length) := List.ofFn (d i.rev).reverse.segments
  have hlist : (List.ofFn f).flatten.reverse = (List.ofFn g).flatten := by
    rw [reverse_flatten_lists, ← ofFn_comp_rev f, List.map_ofFn]
    exact congrArg (fun t => (List.ofFn t).flatten) (funext fun i => ((d i.rev).ofFn_reverse).symm)
  exact (ofFn_reverse _).trans ((congrArg List.reverse (ofFn_flatten C d)).trans
    (hlist.trans (ofFn_flatten C.reverse (fun i => (d i.rev).reverse)).symm))

variable [NeZero n] {R : KPSegmentRepresentationChoice hn hA K H c D ε}

/-- Reversal preserves the ordered product of pairwise weakly unlinked chosen factors when
weakly unlinked pairs have irreducible products. -/
theorem IsPairwiseWeaklyUnlinked.isProductOf_reverse
    {r : ℕ} (hr : 0 < r) {d : Ordering r} (hUn : d.IsPairwiseWeaklyUnlinked)
    (hR : R.IsCoherent) (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K H c D ε)
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P : 𝓡 r}
    (hP : d.IsProductOf R ω P) :
    d.reverse.IsProductOf R ω P := by
  obtain ⟨hd, π, hπ, m, τ, hτ, ⟨e⟩⟩ := hP.exists_of_pos hr
  have hInd : IsKPInducedProduct hn hA K H c D ε d.shape hd π ω P := ⟨m, τ, hτ, ⟨e.symm⟩⟩
  obtain ⟨m', τ', hτ', ⟨e'⟩⟩ := hUn.isKPInducedProduct_reverse hR hpair hcalc hcomm hlink hr hπ hInd
  exact Or.inl ⟨hd, fun i => π i.rev, fun i => hπ i.rev, m', τ', hτ', ⟨e'.symm⟩⟩

/-- When every group of an unlinked enumeration is realized by an irreducible product,
regrouping gives the original product in coarse order and in reverse coarse order. -/
theorem IsPairwiseWeaklyUnlinked.isKPInducedProduct_of_flatten
    {r : ℕ} (hr : 0 < r) (C : BlockShape r)
    {d : ∀ i : Fin C.length, Ordering (C.size i)}
    (hUn : (flatten C d).IsPairwiseWeaklyUnlinked)
    (hR : R.IsCoherent) (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K H c D ε)
    {π : ∀ i : Fin C.length, 𝓡 (C.size i)}
    (hπ : ∀ i, letI := (D (C.size i)).topology; (π i).obj.IsIrreducible)
    {ωπ : ∀ i : Fin C.length, Subgroup.center (𝒢 (C.size i)).Extension →* ℂˣ}
    (hπProd : ∀ i, (d i).IsProductOf R (ωπ i) (π i))
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P : 𝓡 r}
    (hP : (flatten C d).IsProductOf R ω P) :
    let hC := CuspidalSupport.length_pos_of_pos C hr
    IsKPInducedProduct hn hA K H c D ε C hC π ω P ∧
      IsKPInducedProduct hn hA K H c D ε C.reverse hC (fun i => π i.rev) ω P := by
  have hAssoc : KPProductAssociativityProperty hn hA K H c D ε := by
    intro s B hB S hS φ hφ X hX mS ωS τS hτS mB hC mC ω₀ τB τC hτB hτC hXS
    exact (hcalc.assoc s B hB S hS φ hφ X hX mS ωS τS hτS mB hC mC ω₀ τB τC hτB hτC).2.2 hXS
  have hcmp := fun {s} hs B => hcalc.mapData s hs B
  obtain ⟨m, -⟩ := hcalc.mapData r hr C
  obtain ⟨τ, hτ, ⟨e⟩⟩ :=
    (exists_isProductOf_flatten_iff hR hAssoc hcmp hcalc.skew hcalc.radical hcalc.torus
      hr C d π hπ ωπ hπProd m ω).1 P hP
  have hReverse := hUn.isProductOf_reverse hr hR hpair hcalc hcomm hlink hP
  rw [reverse_flatten] at hReverse
  have hπRev (i : Fin C.reverse.length) :
      (d i.rev).reverse.IsProductOf R (ωπ i.rev) (π i.rev) := by
    obtain ⟨Q, hQ, ⟨eQ⟩⟩ := (hπProd i.rev).exists_reverse hR hcomm hcmp
      hcalc.skew hcalc.radical hcalc.torus (C.positive i.rev) (hπ i.rev)
    obtain ⟨hd, πd, hπd, md, τd, hτd, ⟨ed⟩⟩ := hQ.exists_of_pos (C.positive i.rev)
    exact Or.inl ⟨hd, πd, hπd, md, τd, hτd, ⟨eQ ≪≫ ed⟩⟩
  obtain ⟨m', -⟩ := hcalc.mapData r hr C.reverse
  obtain ⟨τ', hτ', ⟨e'⟩⟩ :=
    (exists_isProductOf_flatten_iff hR hAssoc hcmp hcalc.skew hcalc.radical hcalc.torus
      hr C.reverse (fun i => (d i.rev).reverse) (fun i => π i.rev) (fun i => hπ i.rev)
      (fun i => ωπ i.rev) hπRev m' ω).1 P hReverse
  exact ⟨⟨m, τ, hτ, ⟨e.symm⟩⟩, ⟨m', τ', hτ', ⟨e'.symm⟩⟩⟩

/-- A product of an unlinked concatenation gives an embedding and a reversed quotient with
respect to the irreducible products of its two pieces. -/
theorem IsPairwiseWeaklyUnlinked.isKPSubrepresentationAndReverseQuotient_of_append
    {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = r)
    {d₁ : Ordering a} {d₂ : Ordering b} (hUn : (append ha hb h d₁ d₂).IsPairwiseWeaklyUnlinked)
    (hR : R.IsCoherent) (hpair : R.HasIrreducibleUnlinkedPairs)
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcomm : KPProductCommutationProperty hn hA K H c D ε)
    (hlink : KPWeakLinkOrientation hn hA K H c D ε)
    {X : 𝓡 a} {Y : 𝓡 b} (hX : letI := (D a).topology; X.obj.IsIrreducible)
    (hY : letI := (D b).topology; Y.obj.IsIrreducible)
    {ωX : Subgroup.center (𝒢 a).Extension →* ℂˣ} {ωY : Subgroup.center (𝒢 b).Extension →* ℂˣ}
    (hPX : d₁.IsProductOf R ωX X) (hPY : d₂.IsProductOf R ωY Y)
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ} {P : 𝓡 r}
    (hP : (append ha hb h d₁ d₂).IsProductOf R ω P) :
    IsKPSubrepresentationAndReverseQuotient hn hA ha hb h X Y P ω := by
  let C := BlockShape.ofPair a b ha hb h
  let d := blockPairFamily (T := fun s => Ordering s) ha hb h d₁ d₂
  let π := blockPairFamily (T := fun s => 𝓡 s) ha hb h X Y
  let ωπ := blockPairFamily (T := fun s => Subgroup.center (𝒢 s).Extension →* ℂˣ) ha hb h ωX ωY
  have hπProd (i : Fin C.length) : (d i).IsProductOf R (ωπ i) (π i) := by
    change Fin 2 at i
    fin_cases i
    · exact hPX
    · exact hPY
  have hr : 0 < r := by omega
  obtain ⟨hInd, hRev⟩ := hUn.isKPInducedProduct_of_flatten hr C hR hpair hcalc hcomm hlink
    (blockPairFamily_isIrreducible ha hb h X Y hX hY) hπProd hP
  have h' : b + a = r := (Nat.add_comm _ _).trans h
  have hRev' := hRev.of_shape_eq (BlockShape.ofPair_reverse a b ha hb h h') Nat.zero_lt_two
    (blockPairFamily_rev_heq (T := fun s => 𝓡 s) ha hb h h' X Y).symm
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  exact ⟨P, P, hInd, hRev', SmoothRep.isSubrepresentation_self _, SmoothRep.isQuotient_self _⟩

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
