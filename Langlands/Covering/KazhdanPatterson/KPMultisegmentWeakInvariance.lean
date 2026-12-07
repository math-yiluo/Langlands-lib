import Langlands.Covering.KazhdanPatterson.KPMultisegmentEnumerationClause
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductExistence
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCoarseCompatibility
import Langlands.Covering.KazhdanPatterson.KPInducedProductWeakEquivalence
import Langlands.Covering.KazhdanPatterson.KPSegmentAlignment
import Langlands.Covering.KazhdanPatterson.KPSegmentPrecedenceDuality
import Langlands.Covering.KazhdanPatterson.KPSegmentConstituentWeakEquivalence
import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCut
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitProducts
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Langlands.Representation.Classification.SegmentSocleDecreasingHead

/-! # Zelevinsky socles and Langlands heads depend only on the weak class of a multisegment -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData
    (projection ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" => fun s : ℕ =>
  CentralTwoCocycle.pointwiseMul (K s) (_root_.Langlands.KazhdanPatterson.determinantTwist H c)

/-- Weak precedence of cuspidal segments depends only on their weak equivalence classes, when
the positive reducibility exponent of an irreducible base is unique. -/
theorem KPCuspidalSegment.WeaklyPrecedes.of_isWeaklyEquivalent
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {Δ₁ Δ₂ Γ₁ Γ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (h : Δ₁.WeaklyPrecedes Δ₂) (h₁ : Δ₁.IsWeaklyEquivalent Γ₁)
    (h₂ : Δ₂.IsWeaklyEquivalent Γ₂) : Γ₁.WeaklyPrecedes Γ₂ := by
  have hExp := hUnique.exponent_eq_of_isBaseWeaklyEquivalent
  obtain ⟨δ, hΔδ, hprec⟩ := h
  obtain ⟨χ, hχ, hs⟩ := h₂.exists_determinantTwist_support hUnique
  have hδ : δ.IsWeaklyEquivalent (δ.determinantTwist _ _ _ _ _ _ χ hχ hA) :=
    KPCuspidalSegment.isWeaklyEquivalent_of_determinantTwist_support hχ
      (δ.val.support_determinantTwist _ _ _ _ _ _ χ hχ)
  refine ⟨δ.determinantTwist _ _ _ _ _ _ χ hχ hA, ?_, ?_⟩
  · apply (KPCuspidalSegment.weakLabel_eq_iff hExp _ _).mp
    rw [← (KPCuspidalSegment.weakLabel_eq_iff hExp _ _).mpr h₁,
      (KPCuspidalSegment.weakLabel_eq_iff hExp _ _).mpr hΔδ,
      (KPCuspidalSegment.weakLabel_eq_iff hExp _ _).mpr hδ]
  · exact (hprec.determinantTwist hχ).of_support_eq rfl
      ((Δ₂.val.support_determinantTwist _ _ _ _ _ _ χ hχ).trans hs.symm)

/-- Transport along an equality of ranks is heterogeneously equal to the original. -/
private theorem heq_ndrec {P : ℕ → Sort*} {a b : ℕ} (h : a = b) (x : P a) :
    HEq x (Eq.ndrec (motive := P) x h) := by
  subst h
  rfl

omit [NeZero n] in
/-- Two irreducible representations of the same cover have the same weak class exactly when
they are weakly equivalent. -/
private theorem kpWeakClassOf_eq_iff {s : ℕ}
    (X Y : KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε)
    (hX : letI := (D s).topology; X.obj.IsIrreducible)
    (hY : letI := (D s).topology; Y.obj.IsIrreducible) :
    kpWeakClassOf hn K H c D ε X hX = kpWeakClassOf hn K H c D ε Y hY ↔
      (letI := (D s).topology
       IsKPWeaklyEquivalent (inl (𝒢 s)) (projection (𝒢 s)) (D s).continuous_projection
        (projection_inl (𝒢 s)) n hn ε X Y) := by
  have h := KPIndexedWeakClass.of_eq_of_iff (hn := hn) X Y hX hY
  constructor
  · intro hc
    obtain ⟨_, hw⟩ := h.mp hc
    exact hw
  · intro hw
    exact h.mpr ⟨rfl, hw⟩

/-- Representations `Z(Δ)` and `Z(Γ)` of weakly equivalent cuspidal segments have the same weak
class, when the positive reducibility exponent of an irreducible base is unique. -/
theorem KPCuspidalSegment.IsSocleRepresentation.kpWeakClassOf_eq
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      (𝒢 s) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ.IsWeaklyEquivalent Γ)
    {X : KPGenuineSmoothRep.{u, u} (𝒢 Δ.val.degree) (D Δ.val.degree).topology ε}
    {Y : KPGenuineSmoothRep.{u, u} (𝒢 Γ.val.degree) (D Γ.val.degree).topology ε}
    (hX : Δ.IsSocleRepresentation X) (hY : Γ.IsSocleRepresentation Y)
    (hXi : letI := (D Δ.val.degree).topology; X.obj.IsIrreducible)
    (hYi : letI := (D Γ.val.degree).topology; Y.obj.IsIrreducible) :
    kpWeakClassOf hn K H c D ε X hXi = kpWeakClassOf hn K H c D ε Y hYi := by
  obtain ⟨ω, hω⟩ := hX
  have h₁ := ((h.constituents hUnique) ω X).1 hω
  let X' := Eq.ndrec (motive := fun s => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε)
    X h.degree_eq
  have hX'i : letI := (D Γ.val.degree).topology; X'.obj.IsIrreducible := by
    obtain ⟨_, _, _, hsoc⟩ := h₁
    exact hsoc.1
  have hw := KPCuspidalSegment.IsSocleRepresentation.weaklyEquivalent hskew hrad htorus
    (Δ := Γ) ⟨_, h₁⟩ hY
  calc kpWeakClassOf hn K H c D ε X hXi = kpWeakClassOf hn K H c D ε X' hX'i :=
        kpWeakClassOf_eq_of_heq hn K H c D ε h.degree_eq (heq_ndrec _ _) hXi hX'i
    _ = kpWeakClassOf hn K H c D ε Y hYi := (kpWeakClassOf_eq_iff X' Y hX'i hYi).mpr hw

/-- Representations `L(Δ)` and `L(Γ)` of weakly equivalent cuspidal segments have the same weak
class, when the positive reducibility exponent of an irreducible base is unique. -/
theorem KPCuspidalSegment.IsHeadRepresentation.kpWeakClassOf_eq
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      (𝒢 s) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ.IsWeaklyEquivalent Γ)
    {X : KPGenuineSmoothRep.{u, u} (𝒢 Δ.val.degree) (D Δ.val.degree).topology ε}
    {Y : KPGenuineSmoothRep.{u, u} (𝒢 Γ.val.degree) (D Γ.val.degree).topology ε}
    (hX : Δ.IsHeadRepresentation X) (hY : Γ.IsHeadRepresentation Y)
    (hXi : letI := (D Δ.val.degree).topology; X.obj.IsIrreducible)
    (hYi : letI := (D Γ.val.degree).topology; Y.obj.IsIrreducible) :
    kpWeakClassOf hn K H c D ε X hXi = kpWeakClassOf hn K H c D ε Y hYi := by
  obtain ⟨ω, hω⟩ := hX
  have h₁ := ((h.constituents hUnique) ω X).2 hω
  let X' := Eq.ndrec (motive := fun s => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε)
    X h.degree_eq
  have hX'i : letI := (D Γ.val.degree).topology; X'.obj.IsIrreducible := by
    obtain ⟨_, _, _, hhead⟩ := h₁
    exact hhead.1
  have hw := KPCuspidalSegment.IsHeadRepresentation.weaklyEquivalent hskew hrad htorus
    (Δ := Γ) ⟨_, h₁⟩ hY
  calc kpWeakClassOf hn K H c D ε X hXi = kpWeakClassOf hn K H c D ε X' hX'i :=
        kpWeakClassOf_eq_of_heq hn K H c D ε h.degree_eq (heq_ndrec _ _) hXi hX'i
    _ = kpWeakClassOf hn K H c D ε Y hYi := (kpWeakClassOf_eq_iff X' Y hX'i hYi).mpr hw

/-- Block shapes with the same number of blocks and the same sizes are equal. -/
private theorem blockShape_mk_eq {r l : ℕ} {f g : Fin l → ℕ} (h : f = g)
    {p : ∀ i, 0 < f i} {q : ∀ i, 0 < g i} {hs : ∑ i, f i = r} {ht : ∑ i, g i = r} :
    (⟨l, f, p, hs⟩ : BlockShape r) = ⟨l, g, q, ht⟩ := by
  subst h
  rfl

omit [NeZero n] in
/-- Two orderings with position-wise equal segment degrees have the same block shape. -/
private theorem shape_eq_of_forall_degree_eq {r : ℕ}
    {d d₁ : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r} (hl : d.length = d₁.length)
    (hw : ∀ i, (d.segments i).val.degree = (d₁.segments (Fin.cast hl i)).val.degree) :
    d.shape = d₁.shape := by
  obtain ⟨l, s, hs⟩ := d
  obtain ⟨l₁, s₁, hs₁⟩ := d₁
  dsimp only at hl hw
  subst hl
  exact blockShape_mk_eq (funext hw)

/-- Normalized products along equal shapes of position-wise weakly equivalent irreducible
factors, with the same ambient central character, are isomorphic. -/
private theorem kpInduced_iso_of_shape_eq_of_weakClass {r : ℕ} (hr : 0 < r)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      (𝒢 s) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {B B' : BlockShape r} (hBB : B = B') (hB : 0 < B.length) (hB' : 0 < B'.length)
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε)
    (π' : ∀ i : Fin B'.length,
      KPGenuineSmoothRep.{u, u} (𝒢 (B'.size i)) (D (B'.size i)).topology ε)
    (hirr : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (hirr' : ∀ i, letI := (D (B'.size i)).topology; (π' i).obj.IsIrreducible)
    (hw : ∀ i, kpWeakClassOf hn K H c D ε (π i) (hirr i) =
      kpWeakClassOf hn K H c D ε (π' (Fin.cast (congrArg BlockShape.length hBB) i))
        (hirr' (Fin.cast (congrArg BlockShape.length hBB) i)))
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c) (𝒢 r)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (m' : NormalizedTwoCocycle.MapData (blockLeviCocycle B' (fun i => K (B'.size i)) H c) (𝒢 r)
      (MonoidHom.id (rootsOfUnity n F)) (B'.leviEmbedding F))
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
    (τ' : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B')
    (hτ : IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε (fun i => K (B.size i)) H c m
      hA (fun i => D (B.size i)) hB π ω τ)
    (hτ' : IsGenuineMetaplecticTensorProduct B' n (𝒢 r) hn (D r) ε (fun i => K (B'.size i)) H c
      m' hA (fun i => D (B'.size i)) hB' π' ω τ') :
    letI := (D r).topology
    Nonempty ((kpNormalizedInduction (𝒢 r) (D r) hn ε B).obj τ ≅
      (kpNormalizedInduction (𝒢 r) (D r) hn ε B').obj τ') := by
  subst hBB
  have hweak : KPBlockwiseWeaklyEquivalent hn K H c D ε B π π' := fun i =>
    (kpWeakClassOf_eq_iff (π i) (π' i) (hirr i) (hirr' i)).mp (hw i)
  exact kpInduced_iso_of_weakBlockEquivalence hn hA K H c D ε B hB hweak hirr' hr hskew hrad
    htorus m m' ω τ τ' hτ hτ'

omit [NeZero n] in
/-- Position-wise weak equivalence of orderings: `d` and `d₁` have the same number of segments,
and the segment of `d` at each position is weakly equivalent to the segment of `d₁` at the same
position. -/
def KPMultisegmentOrdering.IsPositionwiseWeaklyEquivalent {r : ℕ}
    (d d₁ : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) : Prop :=
  ∃ hl : d.length = d₁.length,
    ∀ i, (d.segments i).IsWeaklyEquivalent (d₁.segments (Fin.cast hl i))

/-- **Products of position-wise weakly equivalent segments.** Let `d` and `d₁` be position-wise
weakly equivalent orderings of positive rank. Then the products of the representations `Z(Δ)`
along `d` and along `d₁` with the same central character `ω` are isomorphic, when the positive
reducibility exponent of an irreducible base is unique. -/
theorem KPMultisegmentOrdering.IsSocleProduct.nonempty_iso_of_isPositionwiseWeaklyEquivalent
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      (𝒢 s) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {r : ℕ} (hr : 0 < r) {d d₁ : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    (hpw : d.IsPositionwiseWeaklyEquivalent d₁)
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ}
    {P P₁ : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε}
    (hP : d.IsSocleProduct ω P) (hP₁ : d₁.IsSocleProduct ω P₁) :
    letI := (D r).topology; Nonempty (P ≅ P₁) := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  obtain ⟨hl, hw⟩ := hpw
  rcases hP with ⟨h, π, hπ, m, τ, hτ, ⟨eP⟩⟩ | ⟨h0, -, -⟩
  · rcases hP₁ with ⟨h₁, π₁, hπ₁, m₁, τ₁, hτ₁, ⟨eP₁⟩⟩ | ⟨h0, -, -⟩
    · have hshape : d.shape = d₁.shape :=
        shape_eq_of_forall_degree_eq hl fun i => (hw i).degree_eq
      have hirr : ∀ i, letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible :=
        fun i => IsKPSegmentSocle.isIrreducible (hπ i).choose_spec
      have hirr₁ : ∀ i, letI := (D (d₁.shape.size i)).topology; (π₁ i).obj.IsIrreducible :=
        fun i => IsKPSegmentSocle.isIrreducible (hπ₁ i).choose_spec
      have hcls : ∀ i, kpWeakClassOf hn K H c D ε (π i) (hirr i) =
          kpWeakClassOf hn K H c D ε (π₁ (Fin.cast (congrArg BlockShape.length hshape) i))
            (hirr₁ (Fin.cast (congrArg BlockShape.length hshape) i)) := fun i =>
        KPCuspidalSegment.IsSocleRepresentation.kpWeakClassOf_eq hUnique hskew hrad htorus
          (hw i) (hπ i) (hπ₁ (Fin.cast hl i)) (hirr i) (hirr₁ (Fin.cast hl i))
      obtain ⟨e⟩ := kpInduced_iso_of_shape_eq_of_weakClass hr hskew hrad htorus hshape h h₁ π π₁
        hirr hirr₁ hcls m m₁ ω τ τ₁ hτ hτ₁
      exact ⟨eP ≪≫ e ≪≫ eP₁.symm⟩
    · exact absurd h0 (d₁.length_pos_of_degree_pos hr).ne'
  · exact absurd h0 (d.length_pos_of_degree_pos hr).ne'

/-- **Cosocle products of position-wise weakly equivalent segments.** Let `d` and `d₁` be
position-wise weakly equivalent orderings of positive rank. Then the products of the
representations `L(Δ)` along `d` and along `d₁` with the same central character `ω` are
isomorphic, when the positive reducibility exponent of an irreducible base is unique. -/
theorem KPMultisegmentOrdering.IsCosocleProduct.nonempty_iso_of_isPositionwiseWeaklyEquivalent
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ),
      (𝒢 s) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    {r : ℕ} (hr : 0 < r) {d d₁ : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    (hpw : d.IsPositionwiseWeaklyEquivalent d₁)
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ}
    {Q Q₁ : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε}
    (hQ : d.IsCosocleProduct ω Q) (hQ₁ : d₁.IsCosocleProduct ω Q₁) :
    letI := (D r).topology; Nonempty (Q ≅ Q₁) := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  obtain ⟨hl, hw⟩ := hpw
  rcases hQ with ⟨h, π, hπ, m, τ, hτ, ⟨eQ⟩⟩ | ⟨h0, -, -⟩
  · rcases hQ₁ with ⟨h₁, π₁, hπ₁, m₁, τ₁, hτ₁, ⟨eQ₁⟩⟩ | ⟨h0, -, -⟩
    · have hshape : d.shape = d₁.shape :=
        shape_eq_of_forall_degree_eq hl fun i => (hw i).degree_eq
      have hirr : ∀ i, letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible :=
        fun i => KPCuspidalSegment.head_isIrreducible (d.segments i) _ (π i) (hπ i).choose_spec
      have hirr₁ : ∀ i, letI := (D (d₁.shape.size i)).topology; (π₁ i).obj.IsIrreducible :=
        fun i => KPCuspidalSegment.head_isIrreducible (d₁.segments i) _ (π₁ i) (hπ₁ i).choose_spec
      have hcls : ∀ i, kpWeakClassOf hn K H c D ε (π i) (hirr i) =
          kpWeakClassOf hn K H c D ε (π₁ (Fin.cast (congrArg BlockShape.length hshape) i))
            (hirr₁ (Fin.cast (congrArg BlockShape.length hshape) i)) := fun i =>
        KPCuspidalSegment.IsHeadRepresentation.kpWeakClassOf_eq hUnique hskew hrad htorus
          (hw i) (hπ i) (hπ₁ (Fin.cast hl i)) (hirr i) (hirr₁ (Fin.cast hl i))
      obtain ⟨e⟩ := kpInduced_iso_of_shape_eq_of_weakClass hr hskew hrad htorus hshape h h₁ π π₁
        hirr hirr₁ hcls m m₁ ω τ τ₁ hτ hτ₁
      exact ⟨eQ ≪≫ e ≪≫ eQ₁.symm⟩
    · exact absurd h0 (d₁.length_pos_of_degree_pos hr).ne'
  · exact absurd h0 (d.length_pos_of_degree_pos hr).ne'

omit [NeZero n] in
/-- Irreducible socles of isomorphic representations are isomorphic. -/
private theorem nonempty_iso_of_isIrreducibleSocle {r : ℕ}
    {Q Q' X X' : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε}
    (e : letI := (D r).topology; Q ≅ Q')
    (hX : letI := (D r).topology; IsIrreducibleSocle Q.obj.representation X.obj.representation)
    (hX' : letI := (D r).topology;
      IsIrreducibleSocle Q'.obj.representation X'.obj.representation) :
    letI := (D r).topology; Nonempty (X ≅ X') := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  obtain ⟨hXirr, j, hj, -⟩ := hX.of_equiv (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e))
  obtain ⟨q⟩ := hX'.nonempty_equiv_of_subrepresentation hXirr j hj
  exact ⟨ObjectProperty.isoMk _ (SmoothRep.mkIso q)⟩

omit [NeZero n] in
/-- Irreducible heads of isomorphic representations are isomorphic. -/
private theorem nonempty_iso_of_isIrreducibleHead {r : ℕ}
    {Q Q' X X' : KPGenuineSmoothRep.{u, u} (𝒢 r) (D r).topology ε}
    (e : letI := (D r).topology; Q ≅ Q')
    (hX : letI := (D r).topology; IsIrreducibleHead Q.obj.representation X.obj.representation)
    (hX' : letI := (D r).topology;
      IsIrreducibleHead Q'.obj.representation X'.obj.representation) :
    letI := (D r).topology; Nonempty (X ≅ X') := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  obtain ⟨hXirr, q, hq, -⟩ := hX.of_equiv (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e))
  obtain ⟨p⟩ := hX'.nonempty_equiv_of_quotient hXirr q hq
  exact ⟨ObjectProperty.isoMk _ (SmoothRep.mkIso p)⟩

omit [NeZero n] in
/-- An ordering of rank zero enumerates the empty multisegment. -/
private theorem multisegment_eq_zero_of_rank_eq_zero {r : ℕ} (hr : r = 0)
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) : d.multisegment = 0 := by
  have h0 : d.length = 0 := by
    by_contra h
    let i : Fin d.length := ⟨0, Nat.pos_of_ne_zero h⟩
    have hpos := (d.segments i).val.degree_pos
    have hle : (d.segments i).val.degree ≤ ∑ j, (d.segments j).val.degree :=
      Finset.single_le_sum (f := fun j => (d.segments j).val.degree)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [d.degree_sum] at hle
    omega
  unfold KPMultisegmentOrdering.multisegment
  rw [List.ofFn_eq_nil_iff.mpr h0]
  rfl

/-- **Position-wise weakly equivalent reordering.** If the multisegments enumerated by `d` and
`d'` are weakly equivalent, there is an ordering `d₁` of the multisegment of `d'` that is
position-wise weakly equivalent to `d`. -/
theorem KPMultisegmentOrdering.exists_isPositionwiseWeaklyEquivalent_of_isWeaklyEquivalent
    (hExp : ∀ (Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hr : Δ.val.rank = Δ'.val.rank),
      Δ.IsBaseWeaklyEquivalent Δ' hr → Δ.val.exponent = Δ'.val.exponent)
    {r : ℕ} (d d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (hm : d.multisegment.IsWeaklyEquivalent d'.multisegment) :
    ∃ d₁ : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r,
      d₁.multisegment = d'.multisegment ∧ d.IsPositionwiseWeaklyEquivalent d₁ := by
  have hperm : ((List.ofFn d.segments).map KPCuspidalSegment.weakLabel).Perm
      ((List.ofFn d'.segments).map KPCuspidalSegment.weakLabel) := by
    apply Multiset.coe_eq_coe.mp
    simpa only [KPMultisegmentOrdering.multisegment, Multiset.map_coe] using
      (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExp _ _).mp hm
  obtain ⟨t, ht, hp⟩ :=
    Langlands.Combinatorics.exists_forall₂_label_eq_of_map_perm KPCuspidalSegment.weakLabel hperm
  have hm₁ : (t : KPMultisegment.{u, u} hn hA K H c D ε) = d'.multisegment :=
    Multiset.coe_eq_coe.mpr hp
  have hsum : ∑ i : Fin t.length, (t.get i).val.degree = r := by
    rw [← d'.multisegment_degree, ← hm₁]
    have h := congrArg List.sum (List.ofFn_getElem_eq_map t (fun Δ => Δ.val.degree))
    simpa only [KPMultisegment.degree, Multiset.map_coe, Multiset.sum_coe, List.sum_ofFn,
      List.get_eq_getElem] using h
  have hl : d.length = t.length := List.length_ofFn.symm.trans ht.length_eq
  refine ⟨⟨t.length, t.get, hsum⟩, ?_, hl, fun i => ?_⟩
  · change (List.ofFn t.get : KPMultisegment.{u, u} hn hA K H c D ε) = _
    rw [List.ofFn_get, hm₁]
  · have h := ht.get (i := i.val) (by simp) (Fin.cast hl i).isLt
    rw [List.get_ofFn] at h
    exact (KPCuspidalSegment.weakLabel_eq_iff hExp _ _).mp h

/-- Position-wise weak equivalence preserves the condition on enumerations in Kaplan, Lapid and
Zou, Theorem 7.5, when the positive reducibility exponent of an irreducible base is unique. -/
theorem KPMultisegmentOrdering.IsPrecedenceOrdered.of_isPositionwiseWeaklyEquivalent
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {r : ℕ} {d d₁ : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    (hpw : d.IsPositionwiseWeaklyEquivalent d₁)
    (hd : d.IsPrecedenceOrdered) : d₁.IsPrecedenceOrdered := by
  obtain ⟨hl, hw⟩ := hpw
  intro i j hij hprec
  exact hd (Fin.cast hl.symm i) (Fin.cast hl.symm j) hij
    (hprec.of_isWeaklyEquivalent hUnique ((hw (Fin.cast hl.symm i)).symm_of_unique hUnique)
      ((hw (Fin.cast hl.symm j)).symm_of_unique hUnique))

end General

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

include hH hψ in
/-- **`Z(m)_ω` depends only on the weak class of `m`.** For the Hilbert-pairing family, under the
segment socle and cosocle theorem and the statements used for enumeration independence, let `X`
realize `Z(m)_ω` along an allowed ordering `d` and `X'` realize `Z(m')_ω` along an allowed
ordering `d'`, with the same central character `ω`. If the multisegments `m` and `m'` are weakly
equivalent, then `X ≅ X'`. -/
theorem KPMultisegmentOrdering.nonempty_iso_of_isZelevinskySocle_of_isWeaklyEquivalent_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    {r : ℕ} (d d' : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (X X' : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε)
    (hX : d.IsZelevinskySocle ω X) (hX' : d'.IsZelevinskySocle ω X')
    (hm : d.multisegment.IsWeaklyEquivalent d'.multisegment) :
    letI := (D r).topology; Nonempty (X ≅ X') := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hUnique : KPReducibilityExponentUnique hn hA Kₕ H c D ε :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε
  have hExp := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε
  obtain ⟨hallowed, Q, hQ, hsoc⟩ := hX
  obtain ⟨hallowed', Q', hQ', hsoc'⟩ := hX'
  suffices hQQ : Nonempty (Q ≅ Q') by
    obtain ⟨e⟩ := hQQ
    exact nonempty_iso_of_isIrreducibleSocle (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε)
      (r := r) (Q := Q) (Q' := Q') (X := X) (X' := X') e hsoc hsoc'
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have hsame : d.multisegment.SameSegments d'.multisegment := by
      unfold KPMultisegment.SameSegments
      rw [multisegment_eq_zero_of_rank_eq_zero hr d, multisegment_eq_zero_of_rank_eq_zero hr d']
    exact (KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily_of_statements
      hζ H hH hn hA c hc ψ hψ D ε hassoc hone hcomm htwo d d' ω hallowed hallowed' hsame).1
        Q Q' hQ hQ'
  · obtain ⟨d₁, hm₁, hpw⟩ :=
      d.exists_isPositionwiseWeaklyEquivalent_of_isWeaklyEquivalent hExp d' hm
    have hallowed₁ : d₁.IsPrecedenceOrdered :=
      hallowed.of_isPositionwiseWeaklyEquivalent hUnique hpw
    have hcompat' : d'.IsCompatible ω :=
      KPMultisegmentOrdering.IsSocleProduct.isCompatible
        (kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ)
        (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
        (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hr hQ'
    have hweak : d₁.multisegment.IsWeaklyEquivalent d'.multisegment :=
      (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExp _ _).mpr (by rw [hm₁])
    have hcompat₁ : d₁.IsCompatible ω :=
      (KPMultisegmentOrdering.isCompatible_iff_of_weakEquivalence_hilbertFamily hζ H hH hn hA c hc
        ψ hψ D ε hr d₁ d' hweak ω).mpr hcompat'
    obtain ⟨P₁, hP₁⟩ := KPMultisegmentOrdering.exists_socleProduct_hilbertFamily hζ H hH hn hA c
      hc ψ hψ D ε hS hr d₁ ω hcompat₁
    have hsame : d₁.multisegment.SameSegments d'.multisegment := by
      unfold KPMultisegment.SameSegments
      rw [hm₁]
    obtain ⟨e₂⟩ := (KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily_of_statements
      hζ H hH hn hA c hc ψ hψ D ε hassoc hone hcomm htwo d₁ d' ω hallowed₁ hallowed' hsame).1
        P₁ Q' hP₁ hQ'
    obtain ⟨e₁⟩ :=
      KPMultisegmentOrdering.IsSocleProduct.nonempty_iso_of_isPositionwiseWeaklyEquivalent
        hUnique (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
        (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hr hpw hQ hP₁
    exact ⟨e₁ ≪≫ e₂⟩

include hH hψ in
/-- **`L(m)_ω` depends only on the weak class of `m`.** For the Hilbert-pairing family, under the
segment socle and cosocle theorem and the statements used for enumeration independence, let `X`
realize `L(m)_ω` along an allowed ordering `d` and `X'` realize `L(m')_ω` along an allowed
ordering `d'`, with the same central character `ω`. If the multisegments `m` and `m'` are weakly
equivalent, then `X ≅ X'`. -/
theorem KPMultisegmentOrdering.nonempty_iso_of_isLanglandsHead_of_isWeaklyEquivalent_hilbertFamily
    (hS : KPSegmentSocleHeadStatement.{u})
    (hassoc : KPProductAssociativityStatement.{u}) (hone : KPOneBlockProductStatement.{u})
    (hcomm : KPIrreducibleProductCommutationStatement.{u})
    (htwo : KPTwoSegmentProductStatement.{u})
    {r : ℕ} (d d' : KPMultisegmentOrdering.{u, u} hn hA Kₕ H c D ε r)
    (ω : Subgroup.center (Gₕ r).Extension →* ℂˣ)
    (X X' : KPGenuineSmoothRep.{u, u} (Gₕ r) (D r).topology ε)
    (hX : d.IsLanglandsHead ω X) (hX' : d'.IsLanglandsHead ω X')
    (hm : d.multisegment.IsWeaklyEquivalent d'.multisegment) :
    letI := (D r).topology; Nonempty (X ≅ X') := by
  let _ : TopologicalSpace (Gₕ r).Extension := (D r).topology
  have hUnique : KPReducibilityExponentUnique hn hA Kₕ H c D ε :=
    kpHilbertFamily_reducibilityExponentUnique hζ H hH hn hA c hc ψ hψ D ε
  have hExp := kpHilbertFamily_exponent_eq hζ H hH hn hA c hc ψ hψ D ε
  obtain ⟨hallowed, Q, hQ, hhead⟩ := hX
  obtain ⟨hallowed', Q', hQ', hhead'⟩ := hX'
  suffices hQQ : Nonempty (Q ≅ Q') by
    obtain ⟨e⟩ := hQQ
    exact nonempty_iso_of_isIrreducibleHead (K := Kₕ) (H := H) (c := c) (D := D) (ε := ε)
      (r := r) (Q := Q) (Q' := Q') (X := X) (X' := X') e hhead hhead'
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have hsame : d.multisegment.SameSegments d'.multisegment := by
      unfold KPMultisegment.SameSegments
      rw [multisegment_eq_zero_of_rank_eq_zero hr d, multisegment_eq_zero_of_rank_eq_zero hr d']
    exact (KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily_of_statements
      hζ H hH hn hA c hc ψ hψ D ε hassoc hone hcomm htwo d d' ω hallowed hallowed' hsame).2
        Q Q' hQ hQ'
  · obtain ⟨d₁, hm₁, hpw⟩ :=
      d.exists_isPositionwiseWeaklyEquivalent_of_isWeaklyEquivalent hExp d' hm
    have hallowed₁ : d₁.IsPrecedenceOrdered :=
      hallowed.of_isPositionwiseWeaklyEquivalent hUnique hpw
    have hcompat' : d'.IsCompatible ω :=
      KPMultisegmentOrdering.IsCosocleProduct.isCompatible
        (kpHilbertFamily_blockComparison hζ H hH hn hA c hc ψ hψ)
        (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
        (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hr hQ'
    have hweak : d₁.multisegment.IsWeaklyEquivalent d'.multisegment :=
      (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExp _ _).mpr (by rw [hm₁])
    have hcompat₁ : d₁.IsCompatible ω :=
      (KPMultisegmentOrdering.isCompatible_iff_of_weakEquivalence_hilbertFamily hζ H hH hn hA c hc
        ψ hψ D ε hr d₁ d' hweak ω).mpr hcompat'
    obtain ⟨Q₁, hQ₁⟩ := KPMultisegmentOrdering.exists_cosocleProduct_hilbertFamily hζ H hH hn hA c
      hc ψ hψ D ε hS hr d₁ ω hcompat₁
    have hsame : d₁.multisegment.SameSegments d'.multisegment := by
      unfold KPMultisegment.SameSegments
      rw [hm₁]
    obtain ⟨e₂⟩ := (KPMultisegmentOrdering.products_iso_of_sameSegments_hilbertFamily_of_statements
      hζ H hH hn hA c hc ψ hψ D ε hassoc hone hcomm htwo d₁ d' ω hallowed₁ hallowed' hsame).2
        Q₁ Q' hQ₁ hQ'
    obtain ⟨e₁⟩ :=
      KPMultisegmentOrdering.IsCosocleProduct.nonempty_iso_of_isPositionwiseWeaklyEquivalent
        hUnique (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH)
        (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ) hr hpw hQ hQ₁
    exact ⟨e₁ ≪≫ e₂⟩

end Langlands.KazhdanPatterson
