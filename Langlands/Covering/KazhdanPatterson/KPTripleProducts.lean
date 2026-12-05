import Langlands.Covering.KazhdanPatterson.KPInducedProduct
import Langlands.Covering.KazhdanPatterson.KPSegmentEmbedding
import Langlands.Covering.KazhdanPatterson.KPOneBlockMetaplecticTensor
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityCriterionProof

/-! # Products of three genuine representations

Induction in stages for three factors, in the language of `IsKPInducedProduct`: for
irreducible `x, y, z` and an irreducible `XY` that is a subrepresentation (quotient, isomorphic
copy) of a product `x × y`, a product `XY × z` is a subrepresentation (quotient, isomorphic copy)
of a product `x × y × z` along the three-block shape `BlockShape.ofTriple`
(`KPProductAssociativityFor.leftTriple`), and symmetrically for `x × YZ`
(`KPProductAssociativityFor.rightTriple`). These follow from `KPProductAssociativityFor`, the
body of `KPProductAssociativityStatement` for one family of cocycles. The module also restates
the one-block statement (`KPOneBlockProductFor`) and Corollary 5.5 of Kaplan, Lapid and Zou
(`KPProductIrreducibilityCriterionFor`) for one family of cocycles, with bridges from the
Kazhdan–Patterson statements, and gives the two-factor form of the corollary
(`KPProductIrreducibilityCriterionFor.pair`). -/

noncomputable section

namespace Langlands

namespace GeneralLinear.BlockShape

/-- The ordered three-block shape `(a, b, c)` of `GL_n`, for positive `a, b, c` with
`a + b + c = n`. -/
def ofTriple {n : ℕ} (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : a + b + c = n) :
    BlockShape n where
  length := 3
  size := ![a, b, c]
  positive := by
    intro i
    fin_cases i <;> assumption
  sum_eq := by simpa [Fin.sum_univ_three] using h

/-- The shape `ofTriple a b c` has three blocks. -/
@[simp]
theorem ofTriple_length {n : ℕ} (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = n) : (ofTriple a b c ha hb hc h).length = 3 := rfl

/-- Reversing the ordered pair shape `(a, b)` gives the ordered pair shape `(b, a)`. -/
theorem ofPair_reverse {n : ℕ} (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (h : a + b = n)
    (h' : b + a = n) : (ofPair a b ha hb h).reverse = ofPair b a hb ha h' := by
  refine ext_of_size rfl fun i => ?_
  fin_cases i <;> rfl

end GeneralLinear.BlockShape

namespace KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open CuspidalSupport.LeviAdmissibility (oneBlock)

universe uT

section Families

variable {T : ℕ → Sort uT}

/-- The family over the three blocks of `BlockShape.ofTriple a b c` with entries `x`, `y`, `z`. -/
def blockTripleFamily {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N) (x : T a) (y : T b) (z : T c) :
    ∀ i : Fin (BlockShape.ofTriple a b c ha hb hc h).length,
      T ((BlockShape.ofTriple a b c ha hb hc h).size i) :=
  Fin.cons x (Fin.cons y (Fin.cons z finZeroElim))

/-- The refinement of the ordered pair shape `(a + b, c)` that splits its first block into
`(a, b)` and keeps its second block. -/
def leftTripleRefinement {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N) :
    Geometric.BlockRefinement (BlockShape.ofPair (a + b) c (Nat.add_pos_left ha b) hc h) :=
  blockPairFamily (T := BlockShape) (Nat.add_pos_left ha b) hc h
    (BlockShape.ofPair a b ha hb rfl) (oneBlock c hc)

/-- The refinement of the ordered pair shape `(a, b + c)` that keeps its first block and splits
its second block into `(b, c)`. -/
def rightTripleRefinement {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N) :
    Geometric.BlockRefinement
      (BlockShape.ofPair a (b + c) ha (Nat.add_pos_left hb c) ((Nat.add_assoc a b c).symm.trans h)) :=
  blockPairFamily (T := BlockShape) ha (Nat.add_pos_left hb c) ((Nat.add_assoc a b c).symm.trans h)
    (oneBlock a ha) (BlockShape.ofPair b c hb hc rfl)

/-- Every block of `leftTripleRefinement` is refined into a nonempty shape. -/
theorem leftTripleRefinement_length_pos {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N) (i : Fin 2) : 0 < (leftTripleRefinement ha hb hc h i).length := by
  fin_cases i
  exacts [Nat.two_pos, Nat.one_pos]

/-- Every block of `rightTripleRefinement` is refined into a nonempty shape. -/
theorem rightTripleRefinement_length_pos {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N) (i : Fin 2) : 0 < (rightTripleRefinement ha hb hc h i).length := by
  fin_cases i
  exacts [Nat.one_pos, Nat.two_pos]

/-- Flattening the left triple refinement gives three blocks. -/
theorem leftTriple_flatten_length {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N) :
    ((BlockShape.ofPair (a + b) c (Nat.add_pos_left ha b) hc h).flatten
      (leftTripleRefinement ha hb hc h)).length = 3 := by
  change ∑ i : Fin 2, (leftTripleRefinement ha hb hc h i).length = 3
  rw [Fin.sum_univ_two]
  rfl

/-- Flattening the right triple refinement gives three blocks. -/
theorem rightTriple_flatten_length {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N) :
    ((BlockShape.ofPair a (b + c) ha (Nat.add_pos_left hb c)
      ((Nat.add_assoc a b c).symm.trans h)).flatten (rightTripleRefinement ha hb hc h)).length =
      3 := by
  change ∑ i : Fin 2, (rightTripleRefinement ha hb hc h i).length = 3
  rw [Fin.sum_univ_two]
  rfl

/-- The position in the flattened left triple shape of the refined block `(i, l)`. -/
theorem leftTriple_flatten_val {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N)
    (p : (i : Fin (BlockShape.ofPair (a + b) c (Nat.add_pos_left ha b) hc h).length) ×
      Fin (leftTripleRefinement ha hb hc h i).length) :
    ((finSigmaFinEquiv p : Fin (∑ i, (leftTripleRefinement ha hb hc h i).length)) : ℕ) =
      if (p.1 : ℕ) = 0 then (p.2 : ℕ) else 2 + p.2 := by
  obtain ⟨i, l⟩ := p
  rw [finSigmaFinEquiv_apply]
  fin_cases i
  · simp
  · simp
    rfl

/-- The position in the flattened right triple shape of the refined block `(i, l)`. -/
theorem rightTriple_flatten_val {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N)
    (p : (i : Fin (BlockShape.ofPair a (b + c) ha (Nat.add_pos_left hb c)
        ((Nat.add_assoc a b c).symm.trans h)).length) ×
      Fin (rightTripleRefinement ha hb hc h i).length) :
    ((finSigmaFinEquiv p : Fin (∑ i, (rightTripleRefinement ha hb hc h i).length)) : ℕ) =
      if (p.1 : ℕ) = 0 then (p.2 : ℕ) else 1 + p.2 := by
  obtain ⟨i, l⟩ := p
  rw [finSigmaFinEquiv_apply]
  fin_cases i
  · simp
  · simp
    rfl

/-- The family over the refined blocks of `leftTripleRefinement`: `(x, y)` on the first block
and `z` on the second. -/
def leftTripleFactors {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N) (x : T a) (y : T b) (z : T c) :
    ∀ (i : Fin (BlockShape.ofPair (a + b) c (Nat.add_pos_left ha b) hc h).length)
      (l : Fin (leftTripleRefinement ha hb hc h i).length),
      T ((leftTripleRefinement ha hb hc h i).size l) :=
  Fin.cons (α := fun i => ∀ l : Fin (leftTripleRefinement ha hb hc h i).length,
      T ((leftTripleRefinement ha hb hc h i).size l))
    (blockPairFamily (T := T) ha hb rfl x y) (Fin.cons (fun _ => z) finZeroElim)

/-- The family over the refined blocks of `rightTripleRefinement`: `x` on the first block and
`(y, z)` on the second. -/
def rightTripleFactors {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N) (x : T a) (y : T b) (z : T c) :
    ∀ (i : Fin (BlockShape.ofPair a (b + c) ha (Nat.add_pos_left hb c)
        ((Nat.add_assoc a b c).symm.trans h)).length)
      (l : Fin (rightTripleRefinement ha hb hc h i).length),
      T ((rightTripleRefinement ha hb hc h i).size l) :=
  Fin.cons (α := fun i => ∀ l : Fin (rightTripleRefinement ha hb hc h i).length,
      T ((rightTripleRefinement ha hb hc h i).size l))
    (fun _ => x) (Fin.cons (blockPairFamily (T := T) hb hc rfl y z) finZeroElim)

/-- Flattening the left triple refinement gives the three-block shape `(a, b, c)`. -/
theorem leftTriple_flatten {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N) :
    (BlockShape.ofPair (a + b) c (Nat.add_pos_left ha b) hc h).flatten
      (leftTripleRefinement ha hb hc h) = BlockShape.ofTriple a b c ha hb hc h := by
  refine BlockShape.ext_of_size (leftTriple_flatten_length ha hb hc h) fun k => ?_
  have hk0 : finSigmaFinEquiv (finSigmaFinEquiv.symm k) = k := Equiv.apply_symm_apply _ _
  have hk := (congrArg Fin.val hk0).symm.trans
    (leftTriple_flatten_val ha hb hc h (finSigmaFinEquiv.symm k))
  clear hk0
  change (leftTripleRefinement ha hb hc h (finSigmaFinEquiv.symm k).1).size
      (finSigmaFinEquiv.symm k).2 = _
  generalize finSigmaFinEquiv.symm k = p at hk ⊢
  obtain ⟨k, hkl⟩ := k
  obtain ⟨i, l⟩ := p
  obtain ⟨l, hl⟩ := l
  fin_cases i
  · have hl2 : l < 2 := hl
    interval_cases l <;> simp at hk <;> subst hk <;> rfl
  · have hl1 : l < 1 := hl
    interval_cases l
    simp at hk
    subst hk
    rfl

/-- Flattening the right triple refinement gives the three-block shape `(a, b, c)`. -/
theorem rightTriple_flatten {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N) :
    (BlockShape.ofPair a (b + c) ha (Nat.add_pos_left hb c)
      ((Nat.add_assoc a b c).symm.trans h)).flatten (rightTripleRefinement ha hb hc h) =
      BlockShape.ofTriple a b c ha hb hc h := by
  refine BlockShape.ext_of_size (rightTriple_flatten_length ha hb hc h) fun k => ?_
  have hk0 : finSigmaFinEquiv (finSigmaFinEquiv.symm k) = k := Equiv.apply_symm_apply _ _
  have hk := (congrArg Fin.val hk0).symm.trans
    (rightTriple_flatten_val ha hb hc h (finSigmaFinEquiv.symm k))
  clear hk0
  change (rightTripleRefinement ha hb hc h (finSigmaFinEquiv.symm k).1).size
      (finSigmaFinEquiv.symm k).2 = _
  generalize finSigmaFinEquiv.symm k = p at hk ⊢
  obtain ⟨k, hkl⟩ := k
  obtain ⟨i, l⟩ := p
  obtain ⟨l, hl⟩ := l
  fin_cases i
  · have hl1 : l < 1 := hl
    interval_cases l
    simp at hk
    subst hk
    rfl
  · have hl2 : l < 2 := hl
    interval_cases l <;> simp at hk <;> subst hk <;> rfl

/-- Flattening `leftTripleFactors x y z` gives the family `(x, y, z)`. -/
theorem leftTripleFactors_flatten_heq {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N) (x : T a) (y : T b) (z : T c) :
    HEq (fun k : Fin ((BlockShape.ofPair (a + b) c (Nat.add_pos_left ha b) hc h).flatten
        (leftTripleRefinement ha hb hc h)).length =>
      leftTripleFactors ha hb hc h x y z (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2)
      (blockTripleFamily (T := T) ha hb hc h x y z) := by
  have hlen := leftTriple_flatten_length ha hb hc h
  refine Function.hfunext (congrArg Fin hlen) fun k k' hkk' => ?_
  have hv : (k : ℕ) = k' := (Fin.heq_ext_iff hlen).mp hkk'
  have hk0 : finSigmaFinEquiv (finSigmaFinEquiv.symm k) = k := Equiv.apply_symm_apply _ _
  have hk := (congrArg Fin.val hk0).symm.trans
    (leftTriple_flatten_val ha hb hc h (finSigmaFinEquiv.symm k))
  generalize finSigmaFinEquiv.symm k = p at hk ⊢
  obtain ⟨i, l⟩ := p
  obtain ⟨l, hl⟩ := l
  obtain ⟨k', hk'⟩ := k'
  simp only [hv] at hk
  fin_cases i
  · have hl2 : l < 2 := hl
    interval_cases l <;> simp at hk <;> subst hk <;> exact HEq.rfl
  · have hl1 : l < 1 := hl
    interval_cases l
    simp at hk
    subst hk
    exact HEq.rfl

/-- Flattening `rightTripleFactors x y z` gives the family `(x, y, z)`. -/
theorem rightTripleFactors_flatten_heq {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N) (x : T a) (y : T b) (z : T c) :
    HEq (fun k : Fin ((BlockShape.ofPair a (b + c) ha (Nat.add_pos_left hb c)
        ((Nat.add_assoc a b c).symm.trans h)).flatten (rightTripleRefinement ha hb hc h)).length =>
      rightTripleFactors ha hb hc h x y z (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2)
      (blockTripleFamily (T := T) ha hb hc h x y z) := by
  have hlen := rightTriple_flatten_length ha hb hc h
  refine Function.hfunext (congrArg Fin hlen) fun k k' hkk' => ?_
  have hv : (k : ℕ) = k' := (Fin.heq_ext_iff hlen).mp hkk'
  have hk0 : finSigmaFinEquiv (finSigmaFinEquiv.symm k) = k := Equiv.apply_symm_apply _ _
  have hk := (congrArg Fin.val hk0).symm.trans
    (rightTriple_flatten_val ha hb hc h (finSigmaFinEquiv.symm k))
  generalize finSigmaFinEquiv.symm k = p at hk ⊢
  obtain ⟨i, l⟩ := p
  obtain ⟨l, hl⟩ := l
  obtain ⟨k', hk'⟩ := k'
  simp only [hv] at hk
  fin_cases i
  · have hl1 : l < 1 := hl
    interval_cases l
    simp at hk
    subst hk
    exact HEq.rfl
  · have hl2 : l < 2 := hl
    interval_cases l <;> simp at hk <;> subst hk <;> exact HEq.rfl

/-- A predicate holding for `x`, `y` and `z` holds along `leftTripleFactors x y z`. -/
theorem leftTripleFactors_forall {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N) {x : T a} {y : T b} {z : T c} (Q : ∀ s, T s → Prop) (hx : Q a x)
    (hy : Q b y) (hz : Q c z) :
    ∀ i l, Q _ (leftTripleFactors ha hb hc h x y z i l) := by
  intro i l
  fin_cases i
  · change Fin 2 at l
    fin_cases l
    exacts [hx, hy]
  · change Fin 1 at l
    fin_cases l
    exact hz

/-- A predicate holding for `x`, `y` and `z` holds along `rightTripleFactors x y z`. -/
theorem rightTripleFactors_forall {N a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c = N) {x : T a} {y : T b} {z : T c} (Q : ∀ s, T s → Prop) (hx : Q a x)
    (hy : Q b y) (hz : Q c z) :
    ∀ i l, Q _ (rightTripleFactors ha hb hc h x y z i l) := by
  intro i l
  fin_cases i
  · change Fin 1 at l
    fin_cases l
    exact hx
  · change Fin 2 at l
    fin_cases l
    exacts [hy, hz]

/-- Reading the pair family `(x, y)` in reverse order gives the pair family `(y, x)` on the
reversed shape. -/
theorem blockPairFamily_rev_heq {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (h' : b + a = N) (x : T a) (y : T b) :
    HEq (blockPairFamily (T := T) hb ha h' y x)
      (fun i : Fin (BlockShape.ofPair a b ha hb h).reverse.length =>
        blockPairFamily (T := T) ha hb h x y i.rev) := by
  refine Function.hfunext rfl fun i i' hii' => ?_
  obtain rfl := eq_of_heq hii'
  fin_cases i <;> exact HEq.rfl

end Families

section Transport

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- A representation isomorphic to a subrepresentation of `B` is a subrepresentation of `B`. -/
theorem _root_.Langlands.SmoothRep.IsSubrepresentation.of_iso_left
    {A A' B : SmoothRep.{0, uG, uV} ℂ G} (e : A ≅ A') (h : A.IsSubrepresentation B) :
    A'.IsSubrepresentation B := by
  obtain ⟨f, hf⟩ := h
  refine ⟨e.inv ≫ f, ?_⟩
  rw [SmoothRep.hom_comp]
  exact hf.comp (SmoothRep.hom_hom_injective e.symm)

/-- A representation isomorphic to a quotient of `B` is a quotient of `B`. -/
theorem _root_.Langlands.SmoothRep.IsQuotient.of_iso_left
    {A A' B : SmoothRep.{0, uG, uV} ℂ G} (e : A ≅ A') (h : A.IsQuotient B) :
    A'.IsQuotient B := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f ≫ e.hom, ?_⟩
  rw [SmoothRep.hom_comp]
  exact (SmoothRep.hom_hom_surjective e).comp hf

/-- Every representation is a subrepresentation of itself. The topology is an implicit
argument so that it is found by unification. -/
theorem _root_.Langlands.SmoothRep.isSubrepresentation_self {H : Type uG} [Group H]
    {_ : TopologicalSpace H} (A : SmoothRep.{0, uG, uV} ℂ H) : A.IsSubrepresentation A :=
  ⟨𝟙 A, SmoothRep.hom_hom_injective (Iso.refl A)⟩

/-- Every representation is a quotient of itself. The topology is an implicit argument so that
it is found by unification. -/
theorem _root_.Langlands.SmoothRep.isQuotient_self {H : Type uG} [Group H]
    {_ : TopologicalSpace H} (A : SmoothRep.{0, uG, uV} ℂ H) : A.IsQuotient A :=
  ⟨𝟙 A, SmoothRep.hom_hom_surjective (Iso.refl A)⟩

end Transport

universe u

attribute [local instance] trivialCoefficientAction

section OneBlockFor

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The conclusion of `KPOneBlockProductStatement` for one family of cocycles `K s` and one
choice of splitting data `D` and faithful character `ε`: for an irreducible genuine `π` with
central character `ω`, the normalized induction along the one-block shape of a metaplectic tensor
product of `(π)` for `ω` is isomorphic to `π`. -/
def KPOneBlockProductFor : Prop :=
  ∀ (m : ℕ) (hm : 0 < m)
    (π : KPGenuineSmoothRep.{u, u} ((K m).pointwiseMul (determinantTwist H c)) (D m).topology ε),
    (letI := (D m).topology; π.obj.IsIrreducible) →
    ∀ (ω : Subgroup.center ((K m).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ),
    (letI := (D m).topology
      ∀ (z : Subgroup.center ((K m).pointwiseMul (determinantTwist H c)).Extension) (v : π.obj),
        π.obj.representation (z : ((K m).pointwiseMul (determinantTwist H c)).Extension) v =
          (ω z : ℂ) • v) →
    ∀ (μ : NormalizedTwoCocycle.MapData
        (blockLeviCocycle (oneBlock m hm) (fun i => K ((oneBlock m hm).size i)) H c)
        ((K m).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
        ((oneBlock m hm).leviEmbedding F))
      (τ : KPGenuineLeviSmoothRep.{u, u} ((K m).pointwiseMul (determinantTwist H c))
        (D m).topology ε (oneBlock m hm)),
      IsGenuineMetaplecticTensorProduct (oneBlock m hm) n
          ((K m).pointwiseMul (determinantTwist H c)) hn (D m) ε
          (fun i => K ((oneBlock m hm).size i)) H c μ hA
          (fun i => D ((oneBlock m hm).size i)) Nat.one_pos (fun _ => π) ω τ →
        Nonempty ((kpNormalizedInduction ((K m).pointwiseMul (determinantTwist H c)) (D m) hn ε
          (oneBlock m hm)).obj τ ≅ π)

end OneBlockFor

/-- `KPOneBlockProductStatement` gives `KPOneBlockProductFor` for the Kazhdan–Patterson
cocycles. -/
theorem kpOneBlockProductFor_of_statement
    (hOne : KPOneBlockProductStatement.{u})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) (c : ℤ)
    (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
    (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
    (D : ∀ s, LocalSplitData (projection
      ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    KPOneBlockProductFor hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c
      D ε := by
  have h := hOne F n hζ hn hA H hH c hc ψ hψ D ε
  exact h

section Associativity

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Associativity of products in the language of `IsKPInducedProduct`. Let `C` be a nonempty
block shape of `r` refined by nonempty shapes `S i`, let `φ i l` be irreducible factors over the
refined blocks and `X i` irreducible factors over the blocks of `C`. Let `I i` be a product of
`(φ i l)_l` along `S i` (at any character `ωS i`), `P` a product of `(X i)_i` along `C` and `Q` a
product of the concatenated family along the flattened shape, both at `ω`. If every `X i` is a
subrepresentation (quotient, isomorphic copy) of `I i`, then `P` is a subrepresentation
(quotient, isomorphic copy) of `Q`. -/
theorem KPProductAssociativityFor.isKPInducedProduct
    (hAs : KPProductAssociativityFor hn hA K H c D ε)
    {r : ℕ} {C : BlockShape r} {hC : 0 < C.length}
    {S : Geometric.BlockRefinement C} {hS : ∀ i, 0 < (S i).length}
    {φ : ∀ (i : Fin C.length) (l : Fin (S i).length),
      KPGenuineSmoothRep.{u, u} ((K ((S i).size l)).pointwiseMul (determinantTwist H c))
        (D ((S i).size l)).topology ε}
    (hφ : ∀ i l, letI := (D ((S i).size l)).topology; (φ i l).obj.IsIrreducible)
    {X : ∀ i : Fin C.length,
      KPGenuineSmoothRep.{u, u} ((K (C.size i)).pointwiseMul (determinantTwist H c))
        (D (C.size i)).topology ε}
    (hX : ∀ i, letI := (D (C.size i)).topology; (X i).obj.IsIrreducible)
    {ωS : ∀ i, Subgroup.center ((K (C.size i)).pointwiseMul
      (determinantTwist H c)).Extension →* ℂˣ}
    {I : ∀ i : Fin C.length,
      KPGenuineSmoothRep.{u, u} ((K (C.size i)).pointwiseMul (determinantTwist H c))
        (D (C.size i)).topology ε}
    (hI : ∀ i, IsKPInducedProduct hn hA K H c D ε (S i) (hS i) (φ i) (ωS i) (I i))
    {hB : 0 < (C.flatten S).length}
    {ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {P Q : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε}
    (hP : IsKPInducedProduct hn hA K H c D ε C hC X ω P)
    (hQ : IsKPInducedProduct hn hA K H c D ε (C.flatten S) hB
      (fun k => φ (finSigmaFinEquiv.symm k).1 (finSigmaFinEquiv.symm k).2) ω Q) :
    ((∀ i, letI := (D (C.size i)).topology; (X i).obj.IsSubrepresentation (I i).obj) →
      letI := (D r).topology; P.obj.IsSubrepresentation Q.obj) ∧
    ((∀ i, letI := (D (C.size i)).topology; (X i).obj.IsQuotient (I i).obj) →
      letI := (D r).topology; P.obj.IsQuotient Q.obj) ∧
    ((∀ i, Nonempty (X i ≅ I i)) → Nonempty (P ≅ Q)) := by
  choose mS τS hτS eS using hI
  obtain ⟨mC, τC, hτC, ⟨eP⟩⟩ := hP
  obtain ⟨mB, τB, hτB, ⟨eQ⟩⟩ := hQ
  have h := hAs r C hC S hS φ hφ X hX mS ωS τS hτS mC hB mB ω τC τB hτC hτB
  refine ⟨fun hsub => ?_, fun hquot => ?_, fun hiso => ?_⟩
  · have h1 := h.1 fun i => by
      let := (D (C.size i)).topology
      exact (hsub i).trans_iso ((ObjectProperty.ι _).mapIso (eS i).some.symm)
    let := (D r).topology
    exact (h1.of_iso_left ((ObjectProperty.ι _).mapIso eP)).trans_iso
      ((ObjectProperty.ι _).mapIso eQ)
  · have h1 := h.2.1 fun i => by
      let := (D (C.size i)).topology
      exact (hquot i).trans_iso ((ObjectProperty.ι _).mapIso (eS i).some.symm)
    let := (D r).topology
    exact (h1.of_iso_left ((ObjectProperty.ι _).mapIso eP)).trans_iso
      ((ObjectProperty.ι _).mapIso eQ)
  · obtain ⟨e⟩ := h.2.2 fun i => ⟨(hiso i).some ≪≫ (eS i).some.symm⟩
    exact ⟨eP.symm ≪≫ e ≪≫ eQ⟩

/-- An irreducible genuine representation `z` with central character `ω₃` is a product of the
one-term family `(z)` along the one-block shape, at `ω₃`. Here `m₁` is a comparison with trivial
cochain for the one-block shape. -/
theorem KPOneBlockProductFor.isKPInducedProduct_self
    (hOne : KPOneBlockProductFor hn hA K H c D ε) {d : ℕ} (hd : 0 < d)
    (m₁ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (oneBlock d hd) (fun i => K ((oneBlock d hd).size i)) H c)
      ((K d).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      ((oneBlock d hd).leviEmbedding F))
    (hm₁ : ∀ g, m₁.cochain g = 1)
    {z : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
    (hz : letI := (D d).topology; z.obj.IsIrreducible)
    {ω₃ : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    (hω₃ : letI := (D d).topology
      ∀ (w : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension) (v : z.obj),
        z.obj.representation (w : ((K d).pointwiseMul (determinantTwist H c)).Extension) v =
          (ω₃ w : ℂ) • v) :
    IsKPInducedProduct hn hA K H c D ε (oneBlock d hd) Nat.one_pos (fun _ => z) ω₃ z := by
  have hJ := isGenuineMetaplecticTensorProduct_of_eq_oneBlockShape K hn H c ε D hA hd
    (oneBlock d hd) rfl m₁ hm₁ Nat.one_pos (fun _ => z) z HEq.rfl hz ω₃ hω₃
  exact ⟨m₁, _, hJ, hOne d hd z hz ω₃ hω₃ m₁ _ hJ⟩

/-- Left associativity for three factors `x, y, z` over blocks `(a, b, d)`. Let `XY` be
irreducible, `I₁` a product of `(x, y)` (at any character), `z` the product of the one-term
family `(z)` at `ω₃`, `P` a product of `(XY, z)` and `Q` a product of `(x, y, z)`, both at `ω`.
If `XY` is a subrepresentation (quotient, isomorphic copy) of `I₁`, then `P` is a
subrepresentation (quotient, isomorphic copy) of `Q`. -/
private theorem KPProductAssociativityFor.leftTriple_add
    (hAs : KPProductAssociativityFor hn hA K H c D ε)
    {N a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (h : a + b + d = N)
    {x : KPGenuineSmoothRep.{u, u} ((K a).pointwiseMul (determinantTwist H c)) (D a).topology ε}
    {y : KPGenuineSmoothRep.{u, u} ((K b).pointwiseMul (determinantTwist H c)) (D b).topology ε}
    {z : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
    (hx : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible)
    (hz : letI := (D d).topology; z.obj.IsIrreducible)
    {XY I₁ : KPGenuineSmoothRep.{u, u} ((K (a + b)).pointwiseMul (determinantTwist H c))
      (D (a + b)).topology ε}
    (hXY : letI := (D (a + b)).topology; XY.obj.IsIrreducible)
    {ω₁ : Subgroup.center ((K (a + b)).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    (hI₁ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb rfl) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb rfl x y) ω₁ I₁)
    {ω₃ : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    (hz₁ : IsKPInducedProduct hn hA K H c D ε (oneBlock d hd) Nat.one_pos (fun _ => z) ω₃ z)
    {ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {P Q : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c))
      (D N).topology ε}
    (hP : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair (a + b) d (Nat.add_pos_left ha b) hd h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        (Nat.add_pos_left ha b) hd h XY z) ω P)
    (hQ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofTriple a b d ha hb hd h)
      (Nat.succ_pos 2)
      (blockTripleFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb hd h x y z) ω Q) :
    ((letI := (D (a + b)).topology; XY.obj.IsSubrepresentation I₁.obj) →
      letI := (D N).topology; P.obj.IsSubrepresentation Q.obj) ∧
    ((letI := (D (a + b)).topology; XY.obj.IsQuotient I₁.obj) →
      letI := (D N).topology; P.obj.IsQuotient Q.obj) ∧
    (Nonempty (XY ≅ I₁) → Nonempty (P ≅ Q)) := by
  have hB : 0 < ((BlockShape.ofPair (a + b) d (Nat.add_pos_left ha b) hd h).flatten
      (leftTripleRefinement ha hb hd h)).length := by
    rw [leftTriple_flatten_length]
    exact Nat.succ_pos 2
  have hQ' := IsKPInducedProduct.of_shape_eq (leftTriple_flatten ha hb hd h).symm hB
    (leftTripleFactors_flatten_heq (T := fun s => KPGenuineSmoothRep.{u, u}
      ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb hd h x y z).symm hQ
  have hφ := leftTripleFactors_forall (T := fun s => KPGenuineSmoothRep.{u, u}
      ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb hd h
    (fun s X => letI := (D s).topology; X.obj.IsIrreducible) hx hy hz
  have hmain := hAs.isKPInducedProduct (S := leftTripleRefinement ha hb hd h)
    (hS := leftTripleRefinement_length_pos ha hb hd h) hφ
    (X := blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        (Nat.add_pos_left ha b) hd h XY z)
    (by intro i; fin_cases i; exacts [hXY, hz])
    (ωS := blockPairFamily (T := fun s => Subgroup.center
        ((K s).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
        (Nat.add_pos_left ha b) hd h ω₁ ω₃)
    (I := blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        (Nat.add_pos_left ha b) hd h I₁ z)
    (by intro i; fin_cases i; exacts [hI₁, hz₁]) hP hQ'
  refine ⟨fun hsub => hmain.1 ?_, fun hquot => hmain.2.1 ?_, fun hiso => hmain.2.2 ?_⟩
  · intro i
    fin_cases i
    exacts [hsub, SmoothRep.isSubrepresentation_self _]
  · intro i
    fin_cases i
    exacts [hquot, SmoothRep.isQuotient_self _]
  · intro i
    fin_cases i
    exacts [hiso, ⟨Iso.refl _⟩]

/-- Right associativity for three factors `x, y, z` over blocks `(a, b, d)`. Let `YZ` be
irreducible, `x` the product of the one-term family `(x)` at `ω₀`, `I₂` a product of `(y, z)`
(at any character), `P` a product of `(x, YZ)` and `Q` a product of `(x, y, z)`, both at `ω`.
If `YZ` is a subrepresentation (quotient, isomorphic copy) of `I₂`, then `P` is a
subrepresentation (quotient, isomorphic copy) of `Q`. -/
private theorem KPProductAssociativityFor.rightTriple_add
    (hAs : KPProductAssociativityFor hn hA K H c D ε)
    {N a b d : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (h : a + b + d = N)
    {x : KPGenuineSmoothRep.{u, u} ((K a).pointwiseMul (determinantTwist H c)) (D a).topology ε}
    {y : KPGenuineSmoothRep.{u, u} ((K b).pointwiseMul (determinantTwist H c)) (D b).topology ε}
    {z : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
    (hx : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible)
    (hz : letI := (D d).topology; z.obj.IsIrreducible)
    {YZ I₂ : KPGenuineSmoothRep.{u, u} ((K (b + d)).pointwiseMul (determinantTwist H c))
      (D (b + d)).topology ε}
    (hYZ : letI := (D (b + d)).topology; YZ.obj.IsIrreducible)
    {ω₀ : Subgroup.center ((K a).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    (hx₁ : IsKPInducedProduct hn hA K H c D ε (oneBlock a ha) Nat.one_pos (fun _ => x) ω₀ x)
    {ω₂ : Subgroup.center ((K (b + d)).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    (hI₂ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair b d hb hd rfl) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) hb hd rfl y z) ω₂ I₂)
    {ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {P Q : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c))
      (D N).topology ε}
    (hP : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair a (b + d) ha (Nat.add_pos_left hb d)
        ((Nat.add_assoc a b d).symm.trans h)) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        ha (Nat.add_pos_left hb d) ((Nat.add_assoc a b d).symm.trans h) x YZ) ω P)
    (hQ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofTriple a b d ha hb hd h)
      (Nat.succ_pos 2)
      (blockTripleFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb hd h x y z) ω Q) :
    ((letI := (D (b + d)).topology; YZ.obj.IsSubrepresentation I₂.obj) →
      letI := (D N).topology; P.obj.IsSubrepresentation Q.obj) ∧
    ((letI := (D (b + d)).topology; YZ.obj.IsQuotient I₂.obj) →
      letI := (D N).topology; P.obj.IsQuotient Q.obj) ∧
    (Nonempty (YZ ≅ I₂) → Nonempty (P ≅ Q)) := by
  have hB : 0 < ((BlockShape.ofPair a (b + d) ha (Nat.add_pos_left hb d)
      ((Nat.add_assoc a b d).symm.trans h)).flatten
      (rightTripleRefinement ha hb hd h)).length := by
    rw [rightTriple_flatten_length]
    exact Nat.succ_pos 2
  have hQ' := IsKPInducedProduct.of_shape_eq (rightTriple_flatten ha hb hd h).symm hB
    (rightTripleFactors_flatten_heq (T := fun s => KPGenuineSmoothRep.{u, u}
      ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb hd h x y z).symm hQ
  have hφ := rightTripleFactors_forall (T := fun s => KPGenuineSmoothRep.{u, u}
      ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb hd h
    (fun s X => letI := (D s).topology; X.obj.IsIrreducible) hx hy hz
  have hmain := hAs.isKPInducedProduct (S := rightTripleRefinement ha hb hd h)
    (hS := rightTripleRefinement_length_pos ha hb hd h) hφ
    (X := blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        ha (Nat.add_pos_left hb d) ((Nat.add_assoc a b d).symm.trans h) x YZ)
    (by intro i; fin_cases i; exacts [hx, hYZ])
    (ωS := blockPairFamily (T := fun s => Subgroup.center
        ((K s).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
        ha (Nat.add_pos_left hb d) ((Nat.add_assoc a b d).symm.trans h) ω₀ ω₂)
    (I := blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        ha (Nat.add_pos_left hb d) ((Nat.add_assoc a b d).symm.trans h) x I₂)
    (by intro i; fin_cases i; exacts [hx₁, hI₂]) hP hQ'
  refine ⟨fun hsub => hmain.1 ?_, fun hquot => hmain.2.1 ?_, fun hiso => hmain.2.2 ?_⟩
  · intro i
    fin_cases i
    exacts [SmoothRep.isSubrepresentation_self _, hsub]
  · intro i
    fin_cases i
    exacts [SmoothRep.isQuotient_self _, hquot]
  · intro i
    fin_cases i
    exacts [⟨Iso.refl _⟩, hiso]

/-- Left associativity for three factors `x, y, z` over blocks `(a, b, d)`, with first pair
block of size `s = a + b`. Let `XY` be irreducible, `I₁` a product of `(x, y)` (at any
character), `z` the product of the one-term family `(z)` at `ω₃`, `P` a product of `(XY, z)`
and `Q` a product of `(x, y, z)`, both at `ω`. If `XY` is a subrepresentation (quotient,
isomorphic copy) of `I₁`, then `P` is a subrepresentation (quotient, isomorphic copy) of `Q`. -/
theorem KPProductAssociativityFor.leftTriple
    (hAs : KPProductAssociativityFor hn hA K H c D ε)
    {N a b d s : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hs : a + b = s) (h : s + d = N)
    {x : KPGenuineSmoothRep.{u, u} ((K a).pointwiseMul (determinantTwist H c)) (D a).topology ε}
    {y : KPGenuineSmoothRep.{u, u} ((K b).pointwiseMul (determinantTwist H c)) (D b).topology ε}
    {z : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
    (hx : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible)
    (hz : letI := (D d).topology; z.obj.IsIrreducible)
    {XY I₁ : KPGenuineSmoothRep.{u, u} ((K s).pointwiseMul (determinantTwist H c))
      (D s).topology ε}
    (hXY : letI := (D s).topology; XY.obj.IsIrreducible)
    {ω₁ : Subgroup.center ((K s).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    (hI₁ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb hs) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb hs x y) ω₁ I₁)
    {ω₃ : Subgroup.center ((K d).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    (hz₁ : IsKPInducedProduct hn hA K H c D ε (oneBlock d hd) Nat.one_pos (fun _ => z) ω₃ z)
    {ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {P Q : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c))
      (D N).topology ε}
    (hP : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair s d (by omega) hd h)
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) (by omega) hd h XY z) ω P)
    (hQ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofTriple a b d ha hb hd (by omega))
      (Nat.succ_pos 2)
      (blockTripleFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb hd (by omega)
        x y z) ω Q) :
    ((letI := (D s).topology; XY.obj.IsSubrepresentation I₁.obj) →
      letI := (D N).topology; P.obj.IsSubrepresentation Q.obj) ∧
    ((letI := (D s).topology; XY.obj.IsQuotient I₁.obj) →
      letI := (D N).topology; P.obj.IsQuotient Q.obj) ∧
    (Nonempty (XY ≅ I₁) → Nonempty (P ≅ Q)) := by
  subst hs
  exact hAs.leftTriple_add ha hb hd h hx hy hz hXY hI₁ hz₁ hP hQ

/-- Right associativity for three factors `x, y, z` over blocks `(a, b, d)`, with second pair
block of size `s = b + d`. Let `YZ` be irreducible, `x` the product of the one-term family
`(x)` at `ω₀`, `I₂` a product of `(y, z)` (at any character), `P` a product of `(x, YZ)` and
`Q` a product of `(x, y, z)`, both at `ω`. If `YZ` is a subrepresentation (quotient, isomorphic
copy) of `I₂`, then `P` is a subrepresentation (quotient, isomorphic copy) of `Q`. -/
theorem KPProductAssociativityFor.rightTriple
    (hAs : KPProductAssociativityFor hn hA K H c D ε)
    {N a b d s : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) (hs : b + d = s) (h : a + s = N)
    {x : KPGenuineSmoothRep.{u, u} ((K a).pointwiseMul (determinantTwist H c)) (D a).topology ε}
    {y : KPGenuineSmoothRep.{u, u} ((K b).pointwiseMul (determinantTwist H c)) (D b).topology ε}
    {z : KPGenuineSmoothRep.{u, u} ((K d).pointwiseMul (determinantTwist H c)) (D d).topology ε}
    (hx : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible)
    (hz : letI := (D d).topology; z.obj.IsIrreducible)
    {YZ I₂ : KPGenuineSmoothRep.{u, u} ((K s).pointwiseMul (determinantTwist H c))
      (D s).topology ε}
    (hYZ : letI := (D s).topology; YZ.obj.IsIrreducible)
    {ω₀ : Subgroup.center ((K a).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    (hx₁ : IsKPInducedProduct hn hA K H c D ε (oneBlock a ha) Nat.one_pos (fun _ => x) ω₀ x)
    {ω₂ : Subgroup.center ((K s).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    (hI₂ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair b d hb hd hs) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) hb hd hs y z) ω₂ I₂)
    {ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {P Q : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c))
      (D N).topology ε}
    (hP : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a s ha (by omega) h)
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha (by omega) h x YZ) ω P)
    (hQ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofTriple a b d ha hb hd (by omega))
      (Nat.succ_pos 2)
      (blockTripleFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb hd (by omega)
        x y z) ω Q) :
    ((letI := (D s).topology; YZ.obj.IsSubrepresentation I₂.obj) →
      letI := (D N).topology; P.obj.IsSubrepresentation Q.obj) ∧
    ((letI := (D s).topology; YZ.obj.IsQuotient I₂.obj) →
      letI := (D N).topology; P.obj.IsQuotient Q.obj) ∧
    (Nonempty (YZ ≅ I₂) → Nonempty (P ≅ Q)) := by
  subst hs
  exact hAs.rightTriple_add ha hb hd (by omega) hx hy hz hYZ hx₁ hI₂ hP hQ

end Associativity

section CriterionFor

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The conclusion of `KPProductIrreducibilityCriterionStatement` (Kaplan, Lapid and Zou,
Corollary 5.5) for one family of cocycles `K s` and one choice of splitting data `D` and
faithful character `ε`. -/
def KPProductIrreducibilityCriterionFor : Prop :=
  ∀ (r : ℕ) (B : BlockShape r) (hB : 0 < B.length)
    (σs : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε),
    (∀ i, letI := (D (B.size i)).topology; (σs i).obj.IsIrreducible) →
    ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
        ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
        (B.leviEmbedding F))
      (m' : NormalizedTwoCocycle.MapData
        (blockLeviCocycle B.reverse (fun i => K (B.reverse.size i)) H c)
        ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
        (B.reverse.leviEmbedding F))
      (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
      (τ : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
        (D r).topology ε B)
      (τ' : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
        (D r).topology ε B.reverse),
      IsGenuineMetaplecticTensorProduct B n ((K r).pointwiseMul (determinantTwist H c)) hn (D r)
        ε (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB σs ω τ →
      IsGenuineMetaplecticTensorProduct B.reverse n ((K r).pointwiseMul (determinantTwist H c))
        hn (D r) ε (fun i => K (B.reverse.size i)) H c m' hA (fun i => D (B.reverse.size i)) hB
        (fun i => σs i.rev) ω τ' →
      ∀ π : KPGenuineSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
        (D r).topology ε,
        letI := (D r).topology
        let P := (kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
          B).obj τ
        let P' := (kpNormalizedInduction ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε
          B.reverse).obj τ'
        Nontrivial π.obj → π.obj.HasFiniteLength →
        π.obj.IsSubrepresentation P.obj → π.obj.IsQuotient P'.obj →
        HasJordanHolderMultiplicity ((kpNormalizedJacquet ((K r).pointwiseMul
          (determinantTwist H c)) (D r) hn ε B).obj P).obj.obj τ.obj.obj 1 →
        π.obj.IsIrreducible

/-- Every metaplectic tensor product `τ` of the family `π` for `ω` along `B` occurs with
Jordan–Hölder multiplicity one in the normalized Jacquet module along `B` of its normalized
induction. -/
def IsKPProductJacquetMultiplicityOne {r : ℕ} (B : BlockShape r) (hB : 0 < B.length)
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} ((K (B.size i)).pointwiseMul (determinantTwist H c))
        (D (B.size i)).topology ε)
    (ω : Subgroup.center ((K r).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ) : Prop :=
  ∀ (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      ((K r).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      (B.leviEmbedding F))
    (τ : KPGenuineLeviSmoothRep.{u, u} ((K r).pointwiseMul (determinantTwist H c))
      (D r).topology ε B),
    IsGenuineMetaplecticTensorProduct B n ((K r).pointwiseMul (determinantTwist H c)) hn (D r) ε
      (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π ω τ →
    letI := (D r).topology
    HasJordanHolderMultiplicity ((kpNormalizedJacquet ((K r).pointwiseMul
      (determinantTwist H c)) (D r) hn ε B).obj ((kpNormalizedInduction
        ((K r).pointwiseMul (determinantTwist H c)) (D r) hn ε B).obj τ)).obj.obj τ.obj.obj 1

end CriterionFor

/-- Kaplan, Lapid and Zou, Corollary 5.5 (`kpProductIrreducibilityCriterion`) gives
`KPProductIrreducibilityCriterionFor` for the Kazhdan–Patterson cocycles. -/
theorem kpProductIrreducibilityCriterionFor
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) (c : ℤ)
    (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
    (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
    (D : ∀ s, LocalSplitData (projection
      ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    KPProductIrreducibilityCriterionFor hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε := by
  have h := kpProductIrreducibilityCriterion F n hζ hn hA H hH c hc ψ hψ D ε
  exact h

section Criterion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Corollary 5.5 of Kaplan, Lapid and Zou for two irreducible factors, in the language of
`IsKPInducedProduct`. Let `P` be a product of `(x, y)` and `Q` a product of `(y, x)`, both at
`ω`, and suppose every metaplectic tensor product of `(x, y)` for `ω` occurs with multiplicity
one in the Jacquet module of its induction. A nonzero representation of finite length that is
a subrepresentation of `P` and a quotient of `Q` is irreducible. -/
theorem KPProductIrreducibilityCriterionFor.pair
    (hCrit : KPProductIrreducibilityCriterionFor hn hA K H c D ε)
    {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N) (h' : b + a = N)
    {x : KPGenuineSmoothRep.{u, u} ((K a).pointwiseMul (determinantTwist H c)) (D a).topology ε}
    {y : KPGenuineSmoothRep.{u, u} ((K b).pointwiseMul (determinantTwist H c)) (D b).topology ε}
    (hx : letI := (D a).topology; x.obj.IsIrreducible)
    (hy : letI := (D b).topology; y.obj.IsIrreducible)
    {ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {P Q π : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c))
      (D N).topology ε}
    (hP : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb h x y) ω P)
    (hQ : IsKPInducedProduct hn hA K H c D ε (BlockShape.ofPair b a hb ha h') Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) hb ha h' y x) ω Q)
    (hmult : IsKPProductJacquetMultiplicityOne hn hA K H c D ε (BlockShape.ofPair a b ha hb h)
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb h x y) ω)
    (hnt : letI := (D N).topology; Nontrivial π.obj)
    (hfin : letI := (D N).topology; π.obj.HasFiniteLength)
    (hsub : letI := (D N).topology; π.obj.IsSubrepresentation P.obj)
    (hquot : letI := (D N).topology; π.obj.IsQuotient Q.obj) :
    letI := (D N).topology; π.obj.IsIrreducible := by
  obtain ⟨m, τ, hτ, ⟨eP⟩⟩ := hP
  have hQ' := hQ.of_shape_eq (BlockShape.ofPair_reverse a b ha hb h h').symm Nat.zero_lt_two
    (blockPairFamily_rev_heq (T := fun s => KPGenuineSmoothRep.{u, u}
      ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb h h' x y)
  obtain ⟨m', τ', hτ', ⟨eQ⟩⟩ := hQ'
  let := (D N).topology
  have hσ : ∀ i, letI := (D ((BlockShape.ofPair a b ha hb h).size i)).topology
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε) ha hb h x y i).obj.IsIrreducible := by
    intro i
    fin_cases i
    exacts [hx, hy]
  exact hCrit N (BlockShape.ofPair a b ha hb h) Nat.zero_lt_two _ hσ m m' ω τ τ' hτ hτ' π hnt hfin
    (hsub.trans_iso ((ObjectProperty.ι _).mapIso eP.symm))
    (hquot.trans_iso ((ObjectProperty.ι _).mapIso eQ.symm)) (hmult m τ hτ)

end Criterion

end KazhdanPatterson

end Langlands
