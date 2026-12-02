import Langlands.Covering.KazhdanPatterson.KPSegment

/-! # Relations among segments of genuine cuspidal representations

Kaplan, Lapid and Zou, Definition 7.3 and §7.1, compare segments as sets of isomorphism
classes. A `KPSegment` presentation supplies the finite set of classes of its twists in
range, with the rank attached to each class. The relations use presentations with an
irreducible quasicuspidal base and its reducibility exponent. Weak equivalence asks
for presentations on a common integer interval with weakly equivalent bases. Linking
uses the union of the sets of classes, and precedence uses the source's inequalities
on presentations on a common cuspidal line. -/

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe uF uA uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Support

variable {A : Type uA} [CommGroup A]
  {σ : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) A}
  {D : ∀ r, LocalSplitData (projection (σ r))} {ε : FaithfulCoefficientCharacter A}

/-- The set of classes of the members of `Δ`. Each class is indexed by the rank of the
group, so the sets of members of two presentations can be compared at different ranks. -/
def KPSegment.support (Δ : KPSegment.{uF, uA, uV} σ D ε) :
    Set (Σ r : ℕ, letI := (D r).topology;
      SmoothRep.IsoClass.{0, max uF uA, uV} ℂ (σ r).Extension) :=
  Set.range fun i : Fin Δ.length =>
    letI := (D Δ.rank).topology;
    ⟨Δ.rank, (Δ.member i).obj.isoClass⟩

end Support

variable {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ r : ℕ, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- A presentation of a cuspidal segment with an irreducible quasicuspidal base and
the reducibility exponent of that base, as in Kaplan, Lapid and Zou, §7.1. -/
abbrev KPCuspidalSegment :=
  {Δ : KPSegment.{uF, uF, uV} (fun r => (K r).pointwiseMul (determinantTwist H c)) D ε //
    (letI := (D Δ.rank).topology;
      Δ.base.obj.IsIrreducible ∧
      IsKPQuasicuspidal ((K Δ.rank).pointwiseMul (determinantTwist H c)) (D Δ.rank) hn
        Δ.base.obj.representation) ∧
    IsKPReducibilityExponent hn hA K H c D ε Δ.rank_pos Δ.base Δ.exponent}

namespace KPCuspidalSegment

variable {hn hA K H c D ε}

/-- The interval beginning at `a` with `length` positions on the same cuspidal line, using
the base and exponent of `Δ`. -/
def interval (Δ : KPCuspidalSegment.{uF, uV} hn hA K H c D ε)
    (a : ℤ) (length : ℕ) (hlength : 0 < length) : KPCuspidalSegment.{uF, uV} hn hA K H c D ε :=
  ⟨{ Δ.val with start := a, length := length, length_pos := hlength }, Δ.property⟩

/-- Weak equivalence of segments (Kaplan, Lapid and Zou, Definition 7.3). The two sets
of classes admit presentations on a common integer interval, with weakly equivalent
cuspidal bases. -/
def IsWeaklyEquivalent (Δ₁ Δ₂ : KPCuspidalSegment.{uF, uV} hn hA K H c D ε) : Prop :=
  ∃ (δ₁ δ₂ : KPCuspidalSegment.{uF, uV} hn hA K H c D ε) (hr : δ₁.val.rank = δ₂.val.rank),
    δ₁.val.support = Δ₁.val.support ∧ δ₂.val.support = Δ₂.val.support ∧
    δ₁.val.start = δ₂.val.start ∧ δ₁.val.length = δ₂.val.length ∧
    (let σ := (K δ₂.val.rank).pointwiseMul (determinantTwist H c)
     let ρ₁ := Eq.ndrec (motive := fun r =>
       letI := (D r).topology;
       GenuineSmoothRep.{uF, uF, uV} (inl ((K r).pointwiseMul (determinantTwist H c))) ε)
       δ₁.val.base hr
     letI := (D δ₂.val.rank).topology;
     IsKPWeaklyEquivalent (inl σ) (projection σ) (D δ₂.val.rank).continuous_projection
       (projection_inl σ) n hn ε ρ₁ δ₂.val.base)

/-- Linked segments have a union that is a segment, and neither contains the other. -/
def IsLinked (Δ₁ Δ₂ : KPCuspidalSegment.{uF, uV} hn hA K H c D ε) : Prop :=
  ¬ Δ₁.val.support ⊆ Δ₂.val.support ∧ ¬ Δ₂.val.support ⊆ Δ₁.val.support ∧
    ∃ Δ : KPCuspidalSegment.{uF, uV} hn hA K H c D ε,
      Δ.val.support = Δ₁.val.support ∪ Δ₂.val.support

/-- A linked pair is in precedence order when it admits presentations `[a₁, b₁]_ρ` and
`[a₂, b₂]_ρ` with `a₁ < a₂`, `b₁ < b₂` and `a₂ ≤ b₁ + 1`. -/
def Precedes (Δ₁ Δ₂ : KPCuspidalSegment.{uF, uV} hn hA K H c D ε) : Prop :=
  IsLinked Δ₁ Δ₂ ∧
    ∃ (δ₁ : KPCuspidalSegment.{uF, uV} hn hA K H c D ε)
      (a₂ : ℤ) (length₂ : ℕ) (h₂ : 0 < length₂),
      δ₁.val.support = Δ₁.val.support ∧
      (δ₁.interval a₂ length₂ h₂).val.support = Δ₂.val.support ∧
      δ₁.val.start < a₂ ∧
      δ₁.val.start + (δ₁.val.length : ℤ) < a₂ + (length₂ : ℤ) ∧
      a₂ ≤ δ₁.val.start + (δ₁.val.length : ℤ)

/-- Weak linkage permits replacing the first segment by a weakly equivalent segment. -/
def IsWeaklyLinked (Δ₁ Δ₂ : KPCuspidalSegment.{uF, uV} hn hA K H c D ε) : Prop :=
  ∃ δ₁ : KPCuspidalSegment.{uF, uV} hn hA K H c D ε,
    IsWeaklyEquivalent Δ₁ δ₁ ∧ IsLinked δ₁ Δ₂

/-- Weak precedence permits replacing the first segment by a weakly equivalent segment. -/
def WeaklyPrecedes (Δ₁ Δ₂ : KPCuspidalSegment.{uF, uV} hn hA K H c D ε) : Prop :=
  ∃ δ₁ : KPCuspidalSegment.{uF, uV} hn hA K H c D ε,
    IsWeaklyEquivalent Δ₁ δ₁ ∧ Precedes δ₁ Δ₂

theorem WeaklyPrecedes.isWeaklyLinked {Δ₁ Δ₂ : KPCuspidalSegment.{uF, uV} hn hA K H c D ε}
    (h : WeaklyPrecedes Δ₁ Δ₂) : IsWeaklyLinked Δ₁ Δ₂ := by
  obtain ⟨δ₁, heq, hprec⟩ := h
  exact ⟨δ₁, heq, hprec.1⟩

end KPCuspidalSegment

end Langlands.KazhdanPatterson
