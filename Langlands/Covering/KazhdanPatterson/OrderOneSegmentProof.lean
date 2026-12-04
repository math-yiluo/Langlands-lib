import Langlands.Covering.KazhdanPatterson.OrderOneSegmentExponent
import Langlands.Covering.KazhdanPatterson.OrderOneConstituentTransport

/-! # The ordinary segment comparison for a degree-one cover

Every step is stated for a segment presentation `Δ₀` with an irreducible quasicuspidal base;
the comparison for a cuspidal segment is the instance at its underlying presentation. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory GeneralLinear Classification
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The packaged carrier of `F` carries the ambient topology. -/
local instance : TopologicalSpace (AllFieldBZ.LocalFieldPackage.ofField F).Carrier :=
  (orderOneLinearData F).topology

variable {hn : ((1 : ℕ) : F) ≠ 0} {hA : ∀ a : rootsOfUnity 1 F, a ^ (1 : ℕ) = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity 1 F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity 1 F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity 1 F)}

local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

/-- The ordinary beginning `A ν ^ a` of a degree-one segment presentation, where `A` is the
projection transport of its irreducible quasicuspidal base and `a` is its integer start. -/
def orderOneSegmentFirst (Δ₀ : KPSegment.{u, u, u} G D ε)
    (hi : letI := (D Δ₀.rank).topology; Δ₀.base.obj.IsIrreducible)
    (hq : letI := (D Δ₀.rank).topology;
      IsKPQuasicuspidal (G Δ₀.rank) (D Δ₀.rank) hn Δ₀.base.obj.representation) :
    SupercuspidalRep.{u, u} (F := F) (n := Δ₀.rank) :=
  orderOneLinearCuspidalTwist (Δ₀.start : ℝ) (orderOneBaseTransport (F := F) Δ₀.base hi hq)

/-- The ordinary segment of the same length beginning at `orderOneSegmentFirst`. -/
def orderOneLinearSegment (Δ₀ : KPSegment.{u, u, u} G D ε)
    (hi : letI := (D Δ₀.rank).topology; Δ₀.base.obj.IsIrreducible)
    (hq : letI := (D Δ₀.rank).topology;
      IsKPQuasicuspidal (G Δ₀.rank) (D Δ₀.rank) hn Δ₀.base.obj.representation) :
    AllFieldBZ.LocalFieldPackage.TopologicalData.Segment.{u, u} (orderOneLinearData F) :=
  { base := ⟨Δ₀.rank, Δ₀.rank_pos, (orderOneSegmentFirst (F := F) Δ₀ hi hq).isoClass⟩
    length := Δ₀.length
    length_pos := Δ₀.length_pos }

set_option backward.isDefEq.respectTransparency.types false in
/-- If `t = s (a + i)`, the transported base twisted by `|det| ^ t` is the transport of the
member of `Δ₀` at the index `i`. -/
def orderOneSegmentMemberIso (Δ₀ : KPSegment.{u, u, u} G D ε)
    (hi : letI := (D Δ₀.rank).topology; Δ₀.base.obj.IsIrreducible)
    (hq : letI := (D Δ₀.rank).topology;
      IsKPQuasicuspidal (G Δ₀.rank) (D Δ₀.rank) hn Δ₀.base.obj.representation)
    (i : ℕ) (t : ℝ) (ht : t = Δ₀.exponent * ((Δ₀.start : ℝ) + i)) :
    (orderOneLinearCuspidalTwist t (orderOneBaseTransport (F := F) Δ₀.base hi hq)).obj ≅
      (orderOneToLinear (G Δ₀.rank) (D Δ₀.rank) ε).obj (Δ₀.member i) :=
  (orderOneRealTwistIso (G Δ₀.rank) (D Δ₀.rank) ε t Δ₀.base).symm ≪≫
    (orderOneToLinear (G Δ₀.rank) (D Δ₀.rank) ε).mapIso
      (eqToIso (congrArg (orderOneBaseTwist Δ₀.base) ht))

set_option backward.isDefEq.respectTransparency.types false in
/-- For step one, the ordinary beginning is the transport of the first member. -/
def orderOneSegmentFirstIso (Δ₀ : KPSegment.{u, u, u} G D ε)
    (hi : letI := (D Δ₀.rank).topology; Δ₀.base.obj.IsIrreducible)
    (hq : letI := (D Δ₀.rank).topology;
      IsKPQuasicuspidal (G Δ₀.rank) (D Δ₀.rank) hn Δ₀.base.obj.representation)
    (he : Δ₀.exponent = 1) :
    (orderOneSegmentFirst (F := F) Δ₀ hi hq).obj ≅
      (orderOneToLinear (G Δ₀.rank) (D Δ₀.rank) ε).obj (Δ₀.member 0) :=
  orderOneSegmentMemberIso Δ₀ hi hq 0 Δ₀.start (by rw [he]; simp)

set_option backward.isDefEq.respectTransparency.types false in
/-- Twisting by `|det| ^ s` after `|det| ^ t` is twisting by `|det| ^ (s + t)`. -/
theorem orderOneLinearCuspidalTwist_twist {n : ℕ} (s t : ℝ)
    (A : SupercuspidalRep.{u, u} (F := F) (n := n)) :
    (orderOneLinearCuspidalTwist s (orderOneLinearCuspidalTwist t A)).obj.representation =
      (orderOneLinearCuspidalTwist (s + t) A).obj.representation := by
  change Langlands.twist _ (Langlands.twist _ _) = Langlands.twist _ _
  rw [Langlands.twist_twist]
  exact congrArg (fun χ => Langlands.twist χ A.obj.representation)
    (realPowerCharacter_add _ s t).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- The ordinary factor at index `i` is the twist of the transported base by
`|det| ^ (i + a)`, by the composition law of real-power characters. -/
theorem orderOneSegmentFactor_representation (Δ₀ : KPSegment.{u, u, u} G D ε)
    (hi : letI := (D Δ₀.rank).topology; Δ₀.base.obj.IsIrreducible)
    (hq : letI := (D Δ₀.rank).topology;
      IsKPQuasicuspidal (G Δ₀.rank) (D Δ₀.rank) hn Δ₀.base.obj.representation)
    (i : Fin (orderOneLinearSegment (F := F) Δ₀ hi hq).length) :
    ((orderOneLinearData F).segmentFactor (orderOneLinearSegment (F := F) Δ₀ hi hq)
      (orderOneSegmentFirst (F := F) Δ₀ hi hq) i).obj.representation =
      (orderOneLinearCuspidalTwist (((i : ℕ) : ℝ) + (Δ₀.start : ℝ))
        (orderOneBaseTransport (F := F) Δ₀.base hi hq)).obj.representation :=
  orderOneLinearCuspidalTwist_twist (F := F) (n := Δ₀.rank) _ _ _

set_option backward.isDefEq.respectTransparency.types false in
/-- The ordinary factor at index `i`, as the twist of the transported base by
`|det| ^ (i + a)`. -/
def orderOneSegmentFactorTwistIso (Δ₀ : KPSegment.{u, u, u} G D ε)
    (hi : letI := (D Δ₀.rank).topology; Δ₀.base.obj.IsIrreducible)
    (hq : letI := (D Δ₀.rank).topology;
      IsKPQuasicuspidal (G Δ₀.rank) (D Δ₀.rank) hn Δ₀.base.obj.representation)
    (i : Fin (orderOneLinearSegment (F := F) Δ₀ hi hq).length) :
    ((orderOneLinearData F).segmentFactor (orderOneLinearSegment (F := F) Δ₀ hi hq)
      (orderOneSegmentFirst (F := F) Δ₀ hi hq) i).obj ≅
      (orderOneLinearCuspidalTwist (((i : ℕ) : ℝ) + (Δ₀.start : ℝ))
        (orderOneBaseTransport (F := F) Δ₀.base hi hq)).obj :=
  SmoothRep.mkIso (equivOfRepresentationEq (orderOneSegmentFactor_representation Δ₀ hi hq i))

set_option backward.isDefEq.respectTransparency.types false in
/-- For step one, each ordinary factor is the transport of the covered member. -/
def orderOneSegmentFactorIso (Δ₀ : KPSegment.{u, u, u} G D ε)
    (hi : letI := (D Δ₀.rank).topology; Δ₀.base.obj.IsIrreducible)
    (hq : letI := (D Δ₀.rank).topology;
      IsKPQuasicuspidal (G Δ₀.rank) (D Δ₀.rank) hn Δ₀.base.obj.representation)
    (he : Δ₀.exponent = 1) (i : Fin (orderOneLinearSegment (F := F) Δ₀ hi hq).length) :
    ((orderOneLinearData F).segmentFactor (orderOneLinearSegment (F := F) Δ₀ hi hq)
      (orderOneSegmentFirst (F := F) Δ₀ hi hq) i).obj ≅
      (orderOneToLinear (G Δ₀.rank) (D Δ₀.rank) ε).obj (Δ₀.member i) :=
  orderOneSegmentFactorTwistIso Δ₀ hi hq i ≪≫
    orderOneSegmentMemberIso Δ₀ hi hq i (((i : ℕ) : ℝ) + (Δ₀.start : ℝ))
      (by rw [he, one_mul, add_comm])

/-- The members of a presentation with an irreducible base are irreducible. -/
theorem orderOneSegmentFactors_isIrreducible (Δ₀ : KPSegment.{u, u, u} G D ε)
    (hi : letI := (D Δ₀.rank).topology; Δ₀.base.obj.IsIrreducible)
    (i : Fin Δ₀.shape.length) :
    letI := (D (Δ₀.shape.size i)).topology
    (Δ₀.factors i).obj.IsIrreducible :=
  orderOneBaseTwist_isIrreducible Δ₀.base hi _

set_option backward.isDefEq.respectTransparency.types false in
/-- For step one, projection transport carries the normalized induction of a metaplectic
tensor product of the members to the ordinary increasing-order segment product. -/
theorem orderOneSegmentInduced_iso (Δ₀ : KPSegment.{u, u, u} G D ε)
    (hi : letI := (D Δ₀.rank).topology; Δ₀.base.obj.IsIrreducible)
    (hq : letI := (D Δ₀.rank).topology;
      IsKPQuasicuspidal (G Δ₀.rank) (D Δ₀.rank) hn Δ₀.base.obj.representation)
    (he : Δ₀.exponent = 1)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ₀.shape (fun i => K (Δ₀.shape.size i)) H c) (G Δ₀.degree)
      (MonoidHom.id (rootsOfUnity 1 F)) (BlockShape.leviEmbedding Δ₀.shape F))
    (χ : Subgroup.center (G Δ₀.degree).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (G Δ₀.degree) (D Δ₀.degree).topology ε Δ₀.shape)
    (ht : IsGenuineMetaplecticTensorProduct Δ₀.shape 1 (G Δ₀.degree) hn (D Δ₀.degree) ε
      (fun i => K (Δ₀.shape.size i)) H c m hA (fun i => D (Δ₀.shape.size i)) Δ₀.length_pos
      Δ₀.factors χ τ) :
    Nonempty ((orderOneToLinear (G Δ₀.degree) (D Δ₀.degree) ε).obj
        ((kpNormalizedInduction (G Δ₀.degree) (D Δ₀.degree) hn ε Δ₀.shape).obj τ) ≅
      (orderOneLinearData F).segmentInduced (orderOneLinearSegment (F := F) Δ₀ hi hq)
        (orderOneSegmentFirst (F := F) Δ₀ hi hq)) := by
  obtain ⟨j⟩ := orderOneInduction_iso_product Δ₀.shape Δ₀.length_pos m Δ₀.factors
    (orderOneSegmentFactors_isIrreducible Δ₀ hi) χ τ ht
  exact ⟨j ≪≫ ((orderOneLinearData F).normalizedProductInductionFunctor Δ₀.shape).mapIso
    (Pi.isoMk fun i => (orderOneSegmentFactorIso Δ₀ hi hq he i).symm)⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- For step one, the covered and ordinary socle and head relations agree on the
normalized induction of a metaplectic tensor product of the members. -/
theorem orderOneSegment_compare (Δ₀ : KPSegment.{u, u, u} G D ε)
    (hi : letI := (D Δ₀.rank).topology; Δ₀.base.obj.IsIrreducible)
    (hq : letI := (D Δ₀.rank).topology;
      IsKPQuasicuspidal (G Δ₀.rank) (D Δ₀.rank) hn Δ₀.base.obj.representation)
    (he : Δ₀.exponent = 1)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ₀.shape (fun i => K (Δ₀.shape.size i)) H c) (G Δ₀.degree)
      (MonoidHom.id (rootsOfUnity 1 F)) (BlockShape.leviEmbedding Δ₀.shape F))
    (χ : Subgroup.center (G Δ₀.degree).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (G Δ₀.degree) (D Δ₀.degree).topology ε Δ₀.shape)
    (ht : IsGenuineMetaplecticTensorProduct Δ₀.shape 1 (G Δ₀.degree) hn (D Δ₀.degree) ε
      (fun i => K (Δ₀.shape.size i)) H c m hA (fun i => D (Δ₀.shape.size i)) Δ₀.length_pos
      Δ₀.factors χ τ)
    (X : KPGenuineSmoothRep.{u, u} (G Δ₀.degree) (D Δ₀.degree).topology ε) :
    letI := (D Δ₀.degree).topology
    let Q := ((kpNormalizedInduction (G Δ₀.degree) (D Δ₀.degree) hn ε Δ₀.shape).obj τ).obj
    let P := (orderOneLinearData F).segmentInduced (orderOneLinearSegment (F := F) Δ₀ hi hq)
      (orderOneSegmentFirst (F := F) Δ₀ hi hq)
    let X₀ := (orderOneToLinear (G Δ₀.degree) (D Δ₀.degree) ε).obj X
    (IsIrreducibleSocle Q.representation X.obj.representation ↔
      IsIrreducibleSocle P.representation X₀.representation) ∧
    (IsIrreducibleHead Q.representation X.obj.representation ↔
      IsIrreducibleHead P.representation X₀.representation) := by
  obtain ⟨j⟩ := orderOneSegmentInduced_iso Δ₀ hi hq he m χ τ ht
  exact orderOneConstituents_iff (G Δ₀.degree) (D Δ₀.degree) ε _ X _ j

set_option backward.isDefEq.respectTransparency.types false in
/-- A constituent with central character `ω` forces the central character of a metaplectic
tensor product of the members to be `ω`. -/
theorem orderOneSegment_matchCharacter (Δ₀ : KPSegment.{u, u, u} G D ε)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle Δ₀.shape (fun i => K (Δ₀.shape.size i)) H c) (G Δ₀.degree)
      (MonoidHom.id (rootsOfUnity 1 F)) (BlockShape.leviEmbedding Δ₀.shape F))
    (χ ω : Subgroup.center (G Δ₀.degree).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (G Δ₀.degree) (D Δ₀.degree).topology ε Δ₀.shape)
    (ht : IsGenuineMetaplecticTensorProduct Δ₀.shape 1 (G Δ₀.degree) hn (D Δ₀.degree) ε
      (fun i => K (Δ₀.shape.size i)) H c m hA (fun i => D (Δ₀.shape.size i)) Δ₀.length_pos
      Δ₀.factors χ τ)
    (X : KPGenuineSmoothRep.{u, u} (G Δ₀.degree) (D Δ₀.degree).topology ε)
    (hX : letI := (D Δ₀.degree).topology;
      HasScalarCharacter X.obj.representation (Subgroup.center (G Δ₀.degree).Extension).subtype ω)
    (h : letI := (D Δ₀.degree).topology
      let Q := ((kpNormalizedInduction (G Δ₀.degree) (D Δ₀.degree) hn ε Δ₀.shape).obj τ).obj
      IsIrreducibleSocle Q.representation X.obj.representation ∨
        IsIrreducibleHead Q.representation X.obj.representation) :
    IsGenuineMetaplecticTensorProduct Δ₀.shape 1 (G Δ₀.degree) hn (D Δ₀.degree) ε
      (fun i => K (Δ₀.shape.size i)) H c m hA (fun i => D (Δ₀.shape.size i)) Δ₀.length_pos
      Δ₀.factors ω τ :=
  orderOneMetaplecticTensor_of_constituent Δ₀.shape (G Δ₀.degree) (D Δ₀.degree) ε hn hA
    (fun i => K (Δ₀.shape.size i)) H c (fun i => D (Δ₀.shape.size i)) Δ₀.length_pos Δ₀.factors
    m τ χ ω ht X hX h

set_option backward.isDefEq.respectTransparency.types false in
/-- For step one, the covered segment socle and head relations for the central character
`ω` are the ordinary socle and head relations of the ordinary segment. -/
theorem orderOneSegment_constituents (Δ₀ : KPSegment.{u, u, u} G D ε)
    (hi : letI := (D Δ₀.rank).topology; Δ₀.base.obj.IsIrreducible)
    (hq : letI := (D Δ₀.rank).topology;
      IsKPQuasicuspidal (G Δ₀.rank) (D Δ₀.rank) hn Δ₀.base.obj.representation)
    (he : Δ₀.exponent = 1)
    (ω : Subgroup.center (G Δ₀.degree).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} (G Δ₀.degree) (D Δ₀.degree).topology ε)
    (hX : letI := (D Δ₀.degree).topology;
      HasScalarCharacter X.obj.representation (Subgroup.center (G Δ₀.degree).Extension).subtype ω) :
    (IsKPSegmentSocle hn hA K H c D ε Δ₀ ω X ↔
      (orderOneLinearData F).IsSegmentSocle (orderOneLinearSegment (F := F) Δ₀ hi hq)
        ((orderOneToLinear (G Δ₀.degree) (D Δ₀.degree) ε).obj X)) ∧
    (IsKPSegmentHead hn hA K H c D ε Δ₀ ω X ↔
      (orderOneLinearData F).IsSegmentHead (orderOneLinearSegment (F := F) Δ₀ hi hq)
        ((orderOneToLinear (G Δ₀.degree) (D Δ₀.degree) ε).obj X)) := by
  have hA₀ : (orderOneLinearSegment (F := F) Δ₀ hi hq).base.IsRepresentedBy
      (orderOneSegmentFirst (F := F) Δ₀ hi hq) := rfl
  obtain ⟨m₀, τ₀, χ₀, ht₀⟩ := exists_orderOneMetaplecticTensor Δ₀.shape (G Δ₀.degree)
    (D Δ₀.degree) ε hn hA (fun i => K (Δ₀.shape.size i)) H c (fun i => D (Δ₀.shape.size i))
    Δ₀.length_pos Δ₀.factors (orderOneSegmentFactors_isIrreducible Δ₀ hi)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨m, τ, ht, h⟩
    exact ⟨_, hA₀, (orderOneSegment_compare Δ₀ hi hq he m ω τ ht X).1.mp h⟩
  · rintro ⟨A', hA', h⟩
    have h' := (orderOneSegment_compare Δ₀ hi hq he m₀ χ₀ τ₀ ht₀ X).1.mpr
      (IsIrreducibleSocle.of_equiv (SmoothRep.equivOfIso
        ((orderOneLinearData F).segmentInducedIsoOfRepresented _ hA' hA₀)) h)
    exact ⟨m₀, τ₀, orderOneSegment_matchCharacter Δ₀ m₀ χ₀ ω τ₀ ht₀ X hX (Or.inl h'), h'⟩
  · rintro ⟨m, τ, ht, h⟩
    exact ⟨_, hA₀, (orderOneSegment_compare Δ₀ hi hq he m ω τ ht X).2.mp h⟩
  · rintro ⟨A', hA', h⟩
    have h' := (orderOneSegment_compare Δ₀ hi hq he m₀ χ₀ τ₀ ht₀ X).2.mpr
      (IsIrreducibleHead.of_equiv (SmoothRep.equivOfIso
        ((orderOneLinearData F).segmentInducedIsoOfRepresented _ hA' hA₀)) h)
    exact ⟨m₀, τ₀, orderOneSegment_matchCharacter Δ₀ m₀ χ₀ ω τ₀ ht₀ X hX (Or.inr h'), h'⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- **Degree-one segment comparison.** In degree one a cuspidal segment has step one; it
corresponds to the ordinary segment beginning at the projection transport of its first
member, with the same members, socles and heads after projection transport. -/
theorem orderOneSegment : OrderOneSegmentStatement.{u} := by
  intro F _ _ _ _ hn hA K H c D ε Δ
  obtain ⟨Δ₀, hΔ⟩ := Δ
  have he : Δ₀.exponent = 1 :=
    orderOneReducibilityExponent_eq_one Δ₀.rank_pos Δ₀.base hΔ.1.1 hΔ.1.2 _ hΔ.2
  exact ⟨he, orderOneSegmentFirst (F := F) Δ₀ hΔ.1.1 hΔ.1.2,
    ⟨orderOneSegmentFirstIso Δ₀ hΔ.1.1 hΔ.1.2 he⟩,
    fun i => ⟨orderOneSegmentFactorIso Δ₀ hΔ.1.1 hΔ.1.2 he i⟩,
    fun ω X hX => orderOneSegment_constituents Δ₀ hΔ.1.1 hΔ.1.2 he ω X hX⟩

end Langlands.KazhdanPatterson
