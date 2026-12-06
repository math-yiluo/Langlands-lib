import Langlands.Covering.KazhdanPatterson.KPInducedProductWeakEquivalence
import Langlands.Covering.KazhdanPatterson.KPMultisegmentEnumeration
import Langlands.Representation.Classification.SegmentProductConcatenation
import Langlands.Representation.CuspidalSupport.MinimalJacquetProof
import Langlands.Group.GL.ReverseBlocks
import Langlands.Covering.KazhdanPatterson.KPMultisegmentDualAssembly

/-! # Regrouping and reversing enumerations of genuine multisegments -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

/-- Normalized inductions along two equal block shapes, of metaplectic tensor products at the
same central character of the same irreducible factors, are isomorphic. The factors are
compared position by position as heterogeneous equalities. -/
theorem kpInduced_iso_of_shape_eq [NeZero n]
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      (K s).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) =
        torusPairing H c t v) (hr : 0 < r)
    {B B' : BlockShape r} (h : B = B') (hB : 0 < B.length) (hB' : 0 < B'.length)
    (π : ∀ i : Fin B.length, KPGenuineSmoothRep.{u, u}
      ((K (B.size i)).pointwiseMul (determinantTwist H c)) (D (B.size i)).topology ε)
    (π' : ∀ i : Fin B'.length, KPGenuineSmoothRep.{u, u}
      ((K (B'.size i)).pointwiseMul (determinantTwist H c)) (D (B'.size i)).topology ε)
    (hπ : ∀ (i : Fin B.length) (i' : Fin B'.length), (i : ℕ) = i' → HEq (π i) (π' i'))
    (hirr : ∀ i, letI := (D (B'.size i)).topology; (π' i).obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      (B.leviEmbedding F))
    (m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B' (fun i => K (B'.size i)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      (B'.leviEmbedding F))
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε B)
    (τ' : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε B')
    (hτ : IsGenuineMetaplecticTensorProduct B n ((K r).pointwiseMul (determinantTwist H c))
      hn (D r) ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ)
    (hτ' : IsGenuineMetaplecticTensorProduct B' n ((K r).pointwiseMul (determinantTwist H c))
      hn (D r) ε (fun i => K (B'.size i)) H c m' hA (fun i => D (B'.size i)) hB' π' ω τ') :
    letI := (D r).topology
    Nonempty ((kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
        B).obj τ ≅
      (kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε B').obj
        τ') := by
  subst h
  have hfun : π = π' := funext fun i => eq_of_heq (hπ i i rfl)
  subst hfun
  have hweak : KPBlockwiseWeaklyEquivalent hn K H c D ε B π π := fun i =>
    letI := (D (B.size i)).topology
    isKPWeaklyEquivalent_of_iso _ _ _ _ n hn ε (Iso.refl (π i))
  exact kpInduced_iso_of_weakBlockEquivalence hn hA K H c D ε B hB hweak hirr hr hskew hrad
    htorus m m' ω τ τ' hτ hτ'

namespace KPMultisegmentOrdering

/-- Two enumerations of the same total degree with the same list of segments are equal. -/
theorem ext_of_ofFn_eq {d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    (h : List.ofFn d.segments = List.ofFn d'.segments) : d = d' := by
  obtain ⟨l, s, hs⟩ := d
  obtain ⟨l', s', hs'⟩ := d'
  have hl : l = l' := by simpa using congrArg List.length h
  subst hl
  have hss : s = s' := List.ofFn_injective h
  subst hss
  rfl

/-- The concatenation of enumerations of the blocks of a shape `C`, block after block. -/
def flatten (C : BlockShape r)
    (e : ∀ i : Fin C.length, KPMultisegmentOrdering.{u, u} hn hA K H c D ε (C.size i)) :
    KPMultisegmentOrdering.{u, u} hn hA K H c D ε r where
  length := ∑ i, (e i).length
  segments k := (e (finSigmaFinEquiv.symm k).1).segments (finSigmaFinEquiv.symm k).2
  degree_sum := by
    calc ∑ k, ((e (finSigmaFinEquiv.symm k).1).segments
            (finSigmaFinEquiv.symm k).2).val.degree
        = ∑ q : (i : Fin C.length) × Fin (e i).length, ((e q.1).segments q.2).val.degree :=
          Fintype.sum_equiv finSigmaFinEquiv.symm _ _ fun _ => rfl
      _ = ∑ i, ∑ j, ((e i).segments j).val.degree :=
          Fintype.sum_sigma' fun i j => ((e i).segments j).val.degree
      _ = ∑ i, C.size i := Finset.sum_congr rfl fun i _ => (e i).degree_sum
      _ = r := C.sum_eq

/-- The shape of a concatenation is the flattening of the block shapes of the pieces. -/
theorem shape_flatten (C : BlockShape r)
    (e : ∀ i : Fin C.length, KPMultisegmentOrdering.{u, u} hn hA K H c D ε (C.size i)) :
    (flatten C e).shape = C.flatten (fun i => (e i).shape) := rfl

/-- The list of a concatenation is the concatenation of the lists. -/
theorem ofFn_flatten (C : BlockShape r)
    (e : ∀ i : Fin C.length, KPMultisegmentOrdering.{u, u} hn hA K H c D ε (C.size i)) :
    List.ofFn (flatten C e).segments =
      (List.ofFn fun i => List.ofFn (e i).segments).flatten :=
  FiniteConcatenation.ofFn_finSigmaFinEquiv (fun i => (e i).length) (fun i => (e i).segments)

/-- The shape of the reversed enumeration is the reversed shape. -/
theorem shape_reverse (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    d.reverse.shape = d.shape.reverse := rfl

/-- The list of the reversed enumeration is the reversed list. -/
theorem ofFn_reverse (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    List.ofFn d.reverse.segments = (List.ofFn d.segments).reverse := by
  simp only [List.ofFn_eq_map, ← List.map_reverse, List.finRange_reverse, List.map_map]
  rfl

/-- An enumeration with one position is its own reverse. -/
theorem reverse_eq_self_of_length_eq_one (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (h : d.length = 1) : d.reverse = d := by
  apply ext_of_ofFn_eq
  rw [ofFn_reverse]
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp ((List.length_ofFn).trans h)
  rw [hx, List.reverse_singleton]

end KPMultisegmentOrdering

/-- The total degree of a list of segments is the sum of the degrees of its members. -/
theorem KPMultisegment.degree_coe (l : List (KPCuspidalSegment.{u, u} hn hA K H c D ε)) :
    KPMultisegment.degree (l : KPMultisegment hn hA K H c D ε) =
      (l.map fun Δ => Δ.val.degree).sum := by
  simp only [KPMultisegment.degree, Multiset.map_coe, Multiset.sum_coe]

/-- The total degree of a concatenation of lists is the sum of the total degrees. -/
theorem KPMultisegment.sum_degree_flatten
    (gs : List (List (KPCuspidalSegment.{u, u} hn hA K H c D ε))) :
    (gs.map fun g : List (KPCuspidalSegment.{u, u} hn hA K H c D ε) =>
      KPMultisegment.degree (g : KPMultisegment hn hA K H c D ε)).sum =
      KPMultisegment.degree (gs.flatten : KPMultisegment hn hA K H c D ε) := by
  induction gs with
  | nil => simp [KPMultisegment.degree]
  | cons g gs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.flatten_cons, KPMultisegment.degree_coe,
      KPMultisegment.degree_coe, KPMultisegment.degree_coe, List.map_append, List.sum_append]

/-- The block shape whose blocks are the degrees of a list of nonempty groups of segments. -/
def kpGroupShape (gs : List (List (KPCuspidalSegment.{u, u} hn hA K H c D ε)))
    (hne : ∀ g ∈ gs, g ≠ [])
    (hsum : (gs.map fun g : List (KPCuspidalSegment.{u, u} hn hA K H c D ε) =>
      KPMultisegment.degree (g : KPMultisegment hn hA K H c D ε)).sum = r) :
    BlockShape r where
  length := gs.length
  size i := KPMultisegment.degree (gs.get i : KPMultisegment hn hA K H c D ε)
  positive i := by
    obtain ⟨x, l, hx⟩ := List.exists_cons_of_ne_nil (hne _ (List.get_mem gs i))
    rw [hx, KPMultisegment.degree_coe, List.map_cons, List.sum_cons]
    exact Nat.add_pos_left x.val.degree_pos _
  sum_eq := by
    rw [← hsum, ← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun k h₁ h₂ => by simp

/-- The enumeration of each group of a grouped list, in the given order. -/
def kpGroupOrdering (gs : List (List (KPCuspidalSegment.{u, u} hn hA K H c D ε)))
    (hne : ∀ g ∈ gs, g ≠ [])
    (hsum : (gs.map fun g : List (KPCuspidalSegment.{u, u} hn hA K H c D ε) =>
      KPMultisegment.degree (g : KPMultisegment hn hA K H c D ε)).sum = r)
    (i : Fin (kpGroupShape gs hne hsum).length) :
    KPMultisegmentOrdering.{u, u} hn hA K H c D ε ((kpGroupShape gs hne hsum).size i) :=
  KPMultisegmentOrdering.ofList (gs.get i)

/-- Concatenating the group enumerations of a grouped list enumerates the joined list. -/
theorem ofFn_flatten_kpGroupOrdering
    (gs : List (List (KPCuspidalSegment.{u, u} hn hA K H c D ε)))
    (hne : ∀ g ∈ gs, g ≠ [])
    (hsum : (gs.map fun g : List (KPCuspidalSegment.{u, u} hn hA K H c D ε) =>
      KPMultisegment.degree (g : KPMultisegment hn hA K H c D ε)).sum = r) :
    List.ofFn (KPMultisegmentOrdering.flatten (kpGroupShape gs hne hsum)
      (kpGroupOrdering gs hne hsum)).segments = gs.flatten := by
  rw [KPMultisegmentOrdering.ofFn_flatten]
  congr 1
  change (List.ofFn fun i : Fin gs.length => List.ofFn (gs.get i).get) = gs
  simp only [List.ofFn_get]

/-- Concatenating the reversed group enumerations enumerates the join of the reversed
groups. -/
theorem ofFn_flatten_reverse_kpGroupOrdering
    (gs : List (List (KPCuspidalSegment.{u, u} hn hA K H c D ε)))
    (hne : ∀ g ∈ gs, g ≠ [])
    (hsum : (gs.map fun g : List (KPCuspidalSegment.{u, u} hn hA K H c D ε) =>
      KPMultisegment.degree (g : KPMultisegment hn hA K H c D ε)).sum = r) :
    List.ofFn (KPMultisegmentOrdering.flatten (kpGroupShape gs hne hsum)
      (fun i => (kpGroupOrdering gs hne hsum i).reverse)).segments =
      (gs.map List.reverse).flatten := by
  rw [KPMultisegmentOrdering.ofFn_flatten]
  congr 1
  simp only [KPMultisegmentOrdering.ofFn_reverse]
  change (List.ofFn fun i : Fin gs.length => (List.ofFn (gs.get i).get).reverse) = _
  simp only [List.ofFn_get]
  exact List.ext_getElem (by simp) fun k h₁ h₂ => by simp

private theorem flatten_map_singleton {α : Type*} (l : List α) :
    (l.map fun x => [x]).flatten = l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.flatten_cons, ih]; rfl

/-- An adjacent pair of an enumeration can be isolated as a group of two, all other
positions forming groups of one. Reversing every group then exchanges the pair. -/
theorem KPMultisegmentOrdering.exists_flatten_of_adjacent
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (s t : List (KPCuspidalSegment.{u, u} hn hA K H c D ε))
    (a b : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (h : List.ofFn d.segments = s ++ a :: b :: t) :
    ∃ (C : BlockShape r) (e : ∀ i : Fin C.length,
        KPMultisegmentOrdering.{u, u} hn hA K H c D ε (C.size i)),
      KPMultisegmentOrdering.flatten C e = d ∧
      List.ofFn (KPMultisegmentOrdering.flatten C (fun i => (e i).reverse)).segments =
        s ++ b :: a :: t ∧
      ∀ i, (∃ x, List.ofFn (e i).segments = [x]) ∨ List.ofFn (e i).segments = [a, b] := by
  let gs : List (List (KPCuspidalSegment.{u, u} hn hA K H c D ε)) :=
    s.map (fun x => [x]) ++ [a, b] :: t.map (fun x => [x])
  have hflat : gs.flatten = s ++ a :: b :: t := by
    simp only [gs, List.flatten_append, List.flatten_cons, flatten_map_singleton]
    rfl
  have hmem : ∀ g ∈ gs, (∃ x, g = [x]) ∨ g = [a, b] := by
    intro g hg
    simp only [gs, List.mem_append, List.mem_cons, List.mem_map] at hg
    rcases hg with ⟨x, -, rfl⟩ | rfl | ⟨x, -, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨x, rfl⟩
  have hne : ∀ g ∈ gs, g ≠ [] := by
    intro g hg
    rcases hmem g hg with ⟨x, rfl⟩ | rfl <;> simp
  have hsum : (gs.map fun g : List (KPCuspidalSegment.{u, u} hn hA K H c D ε) =>
      KPMultisegment.degree (g : KPMultisegment hn hA K H c D ε)).sum = r := by
    rw [KPMultisegment.sum_degree_flatten, hflat, ← h]
    exact d.multisegment_degree
  refine ⟨kpGroupShape gs hne hsum, kpGroupOrdering gs hne hsum, ?_, ?_, ?_⟩
  · apply KPMultisegmentOrdering.ext_of_ofFn_eq
    rw [ofFn_flatten_kpGroupOrdering, hflat, h]
  · rw [ofFn_flatten_reverse_kpGroupOrdering]
    simp only [gs, List.map_append, List.map_cons, List.map_map, List.flatten_append,
      List.flatten_cons]
    have hsingle : (List.reverse ∘ fun x : KPCuspidalSegment.{u, u} hn hA K H c D ε => [x]) =
        fun x => [x] := funext fun x => List.reverse_singleton
    rw [hsingle, flatten_map_singleton, flatten_map_singleton]
    rfl
  · intro i
    change (∃ x, List.ofFn (gs.get i).get = [x]) ∨ List.ofFn (gs.get i).get = [a, b]
    rw [List.ofFn_get]
    exact hmem _ (List.get_mem gs i)

end Langlands.KazhdanPatterson
