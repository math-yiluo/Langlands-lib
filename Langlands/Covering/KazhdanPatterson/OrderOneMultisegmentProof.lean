import Langlands.Covering.KazhdanPatterson.OrderOneMultisegmentStatement
import Langlands.Covering.KazhdanPatterson.OrderOneSegmentPrecedence
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductRankZero
import Langlands.Representation.Classification.OrderedMultisegmentHeadReduction
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Langlands.Representation.Classification.HeadTargetTransport

/-! # The degree-one multisegment comparison -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory GeneralLinear Classification
open NormalizedTwoCocycle.Extension (projection)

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

section Blocks

set_option backward.isDefEq.respectTransparency.types false in
/-- A covered segment socle or head for `ω` is irreducible and has central character `ω`. -/
theorem orderOneSegmentBlock_character (Δ₀ : KPSegment.{u, u, u} G D ε)
    (ω : Subgroup.center (G Δ₀.degree).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} (G Δ₀.degree) (D Δ₀.degree).topology ε)
    (h : IsKPSegmentSocle hn hA K H c D ε Δ₀ ω X ∨ IsKPSegmentHead hn hA K H c D ε Δ₀ ω X) :
    letI := (D Δ₀.degree).topology
    X.obj.IsIrreducible ∧
      HasScalarCharacter X.obj.representation (Subgroup.center (G Δ₀.degree).Extension).subtype ω := by
  let := (D Δ₀.degree).topology
  rcases h with ⟨m, τ, ht, hi, j, hj, _⟩ | ⟨m, τ, ht, hi, q, hq, _⟩
  · have hI := kpNormalizedInduction_hasCentralCharacter (G Δ₀.degree) (D Δ₀.degree) hn ε
      Δ₀.shape ω τ (fun z w => ht.2.1 z w)
    have hQ : HasScalarCharacter
        ((kpNormalizedInduction (G Δ₀.degree) (D Δ₀.degree) hn ε Δ₀.shape).obj τ).obj.representation
        (Subgroup.center (G Δ₀.degree).Extension).subtype ω := fun z w => hI z w
    exact ⟨hi, hQ.of_injective j hj⟩
  · have hI := kpNormalizedInduction_hasCentralCharacter (G Δ₀.degree) (D Δ₀.degree) hn ε
      Δ₀.shape ω τ (fun z w => ht.2.1 z w)
    have hQ : HasScalarCharacter
        ((kpNormalizedInduction (G Δ₀.degree) (D Δ₀.degree) hn ε Δ₀.shape).obj τ).obj.representation
        (Subgroup.center (G Δ₀.degree).Extension).subtype ω := fun z w => hI z w
    exact ⟨hi, hQ.of_surjective q hq⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- For step one, a covered segment socle is irreducible and transports to an ordinary
segment socle. -/
theorem orderOneSegmentSocle_transport (Δ₀ : KPSegment.{u, u, u} G D ε)
    (hi : letI := (D Δ₀.rank).topology; Δ₀.base.obj.IsIrreducible)
    (hq : letI := (D Δ₀.rank).topology;
      IsKPQuasicuspidal (G Δ₀.rank) (D Δ₀.rank) hn Δ₀.base.obj.representation)
    (he : Δ₀.exponent = 1)
    (ω : Subgroup.center (G Δ₀.degree).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} (G Δ₀.degree) (D Δ₀.degree).topology ε)
    (h : IsKPSegmentSocle hn hA K H c D ε Δ₀ ω X) :
    (letI := (D Δ₀.degree).topology; X.obj.IsIrreducible) ∧
      (orderOneLinearData F).IsSegmentSocle (orderOneLinearSegment (F := F) Δ₀ hi hq)
        ((orderOneToLinear (G Δ₀.degree) (D Δ₀.degree) ε).obj X) := by
  have hs := orderOneSegmentBlock_character Δ₀ ω X (Or.inl h)
  exact ⟨hs.1, (orderOneSegment_constituents Δ₀ hi hq he ω X hs.2).1.mp h⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- For step one, a covered segment head is irreducible and transports to an ordinary
segment head. -/
theorem orderOneSegmentHead_transport (Δ₀ : KPSegment.{u, u, u} G D ε)
    (hi : letI := (D Δ₀.rank).topology; Δ₀.base.obj.IsIrreducible)
    (hq : letI := (D Δ₀.rank).topology;
      IsKPQuasicuspidal (G Δ₀.rank) (D Δ₀.rank) hn Δ₀.base.obj.representation)
    (he : Δ₀.exponent = 1)
    (ω : Subgroup.center (G Δ₀.degree).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} (G Δ₀.degree) (D Δ₀.degree).topology ε)
    (h : IsKPSegmentHead hn hA K H c D ε Δ₀ ω X) :
    (letI := (D Δ₀.degree).topology; X.obj.IsIrreducible) ∧
      (orderOneLinearData F).IsSegmentHead (orderOneLinearSegment (F := F) Δ₀ hi hq)
        ((orderOneToLinear (G Δ₀.degree) (D Δ₀.degree) ε).obj X) := by
  have hs := orderOneSegmentBlock_character Δ₀ ω X (Or.inr h)
  exact ⟨hs.1, (orderOneSegment_constituents Δ₀ hi hq he ω X hs.2).2.mp h⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- For step one, the covered lift of an ordinary segment socle is a covered segment socle,
for the central character of a metaplectic tensor product of the members. -/
theorem orderOneSegmentSocle_lift (Δ₀ : KPSegment.{u, u, u} G D ε)
    (hi : letI := (D Δ₀.rank).topology; Δ₀.base.obj.IsIrreducible)
    (hq : letI := (D Δ₀.rank).topology;
      IsKPQuasicuspidal (G Δ₀.rank) (D Δ₀.rank) hn Δ₀.base.obj.representation)
    (he : Δ₀.exponent = 1)
    (Y : SmoothRep.{0, u, u} ℂ (GeneralLinear Δ₀.degree F))
    (h : (orderOneLinearData F).IsSegmentSocle (orderOneLinearSegment (F := F) Δ₀ hi hq) Y) :
    ∃ χ, IsKPSegmentSocle hn hA K H c D ε Δ₀ χ
      ((orderOneFromLinear (G Δ₀.degree) (D Δ₀.degree) ε).obj Y) := by
  have hA₀ : (orderOneLinearSegment (F := F) Δ₀ hi hq).base.IsRepresentedBy
      (orderOneSegmentFirst (F := F) Δ₀ hi hq) := rfl
  obtain ⟨m₀, τ₀, χ₀, ht₀⟩ := exists_orderOneMetaplecticTensor Δ₀.shape (G Δ₀.degree)
    (D Δ₀.degree) ε hn hA (fun i => K (Δ₀.shape.size i)) H c (fun i => D (Δ₀.shape.size i))
    Δ₀.length_pos Δ₀.factors (orderOneSegmentFactors_isIrreducible Δ₀ hi)
  obtain ⟨A', hA', hY⟩ := h
  let e := SmoothRep.equivOfIso (orderOneLinearRoundTrip (G Δ₀.degree) (D Δ₀.degree) ε Y).symm
  exact ⟨χ₀, m₀, τ₀, ht₀, (orderOneSegment_compare Δ₀ hi hq he m₀ χ₀ τ₀ ht₀
    ((orderOneFromLinear (G Δ₀.degree) (D Δ₀.degree) ε).obj Y)).1.mpr
    ((IsIrreducibleSocle.of_equiv (SmoothRep.equivOfIso
      ((orderOneLinearData F).segmentInducedIsoOfRepresented _ hA' hA₀)) hY).of_targetEquiv e)⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- For step one, the covered lift of an ordinary segment head is a covered segment head,
for the central character of a metaplectic tensor product of the members. -/
theorem orderOneSegmentHead_lift (Δ₀ : KPSegment.{u, u, u} G D ε)
    (hi : letI := (D Δ₀.rank).topology; Δ₀.base.obj.IsIrreducible)
    (hq : letI := (D Δ₀.rank).topology;
      IsKPQuasicuspidal (G Δ₀.rank) (D Δ₀.rank) hn Δ₀.base.obj.representation)
    (he : Δ₀.exponent = 1)
    (Y : SmoothRep.{0, u, u} ℂ (GeneralLinear Δ₀.degree F))
    (h : (orderOneLinearData F).IsSegmentHead (orderOneLinearSegment (F := F) Δ₀ hi hq) Y) :
    ∃ χ, IsKPSegmentHead hn hA K H c D ε Δ₀ χ
      ((orderOneFromLinear (G Δ₀.degree) (D Δ₀.degree) ε).obj Y) := by
  have hA₀ : (orderOneLinearSegment (F := F) Δ₀ hi hq).base.IsRepresentedBy
      (orderOneSegmentFirst (F := F) Δ₀ hi hq) := rfl
  obtain ⟨m₀, τ₀, χ₀, ht₀⟩ := exists_orderOneMetaplecticTensor Δ₀.shape (G Δ₀.degree)
    (D Δ₀.degree) ε hn hA (fun i => K (Δ₀.shape.size i)) H c (fun i => D (Δ₀.shape.size i))
    Δ₀.length_pos Δ₀.factors (orderOneSegmentFactors_isIrreducible Δ₀ hi)
  obtain ⟨A', hA', hY⟩ := h
  let e := SmoothRep.equivOfIso (orderOneLinearRoundTrip (G Δ₀.degree) (D Δ₀.degree) ε Y).symm
  exact ⟨χ₀, m₀, τ₀, ht₀, (orderOneSegment_compare Δ₀ hi hq he m₀ χ₀ τ₀ ht₀
    ((orderOneFromLinear (G Δ₀.degree) (D Δ₀.degree) ε).obj Y)).2.mpr
    ((IsIrreducibleHead.of_equiv (SmoothRep.equivOfIso
      ((orderOneLinearData F).segmentInducedIsoOfRepresented _ hA' hA₀)) hY).of_targetEquiv e)⟩

/-- The ordinary beginning of a cuspidal segment is the transport of its first member. -/
theorem orderOneCuspidalFirst_iso (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Nonempty ((orderOneCuspidalFirst (F := F) Δ).obj ≅
      (orderOneToLinear (G Δ.val.rank) (D Δ.val.rank) ε).obj (Δ.val.member 0)) :=
  ⟨orderOneSegmentFirstIso Δ.val Δ.property.1.1 Δ.property.1.2 (orderOneSegment_exponent Δ)⟩

/-- `orderOneSegmentSocle_transport` for a cuspidal segment. -/
theorem orderOneCuspidalSocle_transport (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε)
    (h : IsKPSegmentSocle hn hA K H c D ε Δ.val ω X) :
    (letI := (D Δ.val.degree).topology; X.obj.IsIrreducible) ∧
      (orderOneLinearData F).IsSegmentSocle (orderOneCuspidalLinear (F := F) Δ)
        ((orderOneToLinear (G Δ.val.degree) (D Δ.val.degree) ε).obj X) :=
  orderOneSegmentSocle_transport Δ.val Δ.property.1.1 Δ.property.1.2
    (orderOneSegment_exponent Δ) ω X h

/-- `orderOneSegmentHead_transport` for a cuspidal segment. -/
theorem orderOneCuspidalHead_transport (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (ω : Subgroup.center (G Δ.val.degree).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} (G Δ.val.degree) (D Δ.val.degree).topology ε)
    (h : IsKPSegmentHead hn hA K H c D ε Δ.val ω X) :
    (letI := (D Δ.val.degree).topology; X.obj.IsIrreducible) ∧
      (orderOneLinearData F).IsSegmentHead (orderOneCuspidalLinear (F := F) Δ)
        ((orderOneToLinear (G Δ.val.degree) (D Δ.val.degree) ε).obj X) :=
  orderOneSegmentHead_transport Δ.val Δ.property.1.1 Δ.property.1.2
    (orderOneSegment_exponent Δ) ω X h

/-- `orderOneSegmentSocle_lift` for a cuspidal segment. -/
theorem orderOneCuspidalSocle_lift (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (Y : SmoothRep.{0, u, u} ℂ (GeneralLinear Δ.val.degree F))
    (h : (orderOneLinearData F).IsSegmentSocle (orderOneCuspidalLinear (F := F) Δ) Y) :
    ∃ χ, IsKPSegmentSocle hn hA K H c D ε Δ.val χ
      ((orderOneFromLinear (G Δ.val.degree) (D Δ.val.degree) ε).obj Y) :=
  orderOneSegmentSocle_lift Δ.val Δ.property.1.1 Δ.property.1.2
    (orderOneSegment_exponent Δ) Y h

/-- `orderOneSegmentHead_lift` for a cuspidal segment. -/
theorem orderOneCuspidalHead_lift (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (Y : SmoothRep.{0, u, u} ℂ (GeneralLinear Δ.val.degree F))
    (h : (orderOneLinearData F).IsSegmentHead (orderOneCuspidalLinear (F := F) Δ) Y) :
    ∃ χ, IsKPSegmentHead hn hA K H c D ε Δ.val χ
      ((orderOneFromLinear (G Δ.val.degree) (D Δ.val.degree) ε).obj Y) :=
  orderOneSegmentHead_lift Δ.val Δ.property.1.1 Δ.property.1.2
    (orderOneSegment_exponent Δ) Y h

end Blocks

section Products

variable {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)

/-- The ordinary segments of the members of `d`. -/
abbrev orderOneMultisegmentLinear (i : Fin d.length) :
    AllFieldBZ.LocalFieldPackage.TopologicalData.Segment.{u, u} (orderOneLinearData F) :=
  orderOneCuspidalLinear (F := F) (d.segments i)

/-- Families of ordinary blocks of the degrees of the members of `d`. -/
abbrev OrderOneMultisegmentBlocks :=
  ∀ i : Fin d.length, SmoothRep.{0, u, u} ℂ
    (GeneralLinear (orderOneMultisegmentLinear d i).degree
      (AllFieldBZ.LocalFieldPackage.ofField F).Carrier)

/-- The ordinary segment product datum of `d` with the given blocks. -/
def orderOneMultisegmentDatum (blocks : OrderOneMultisegmentBlocks d) :
    (orderOneLinearData F).SegmentProductDatum.{u, u} r :=
  ⟨d.length, orderOneMultisegmentLinear d, d.degree_sum, blocks⟩

/-- The ordinary transports of covered blocks of the degrees of the members of `d`. -/
def orderOneMultisegmentTransport
    (π : ∀ i : Fin d.length,
      KPGenuineSmoothRep.{u, u} (G (d.shape.size i)) (D (d.shape.size i)).topology ε) :
    OrderOneMultisegmentBlocks d := fun i =>
  (orderOneToLinear (G (d.shape.size i)) (D (d.shape.size i)) ε).obj (π i)

/-- The covered lifts of ordinary blocks of the degrees of the members of `d`. -/
def orderOneMultisegmentLift (A : OrderOneMultisegmentBlocks d) :
    ∀ i : Fin d.length,
      KPGenuineSmoothRep.{u, u} (G (d.shape.size i)) (D (d.shape.size i)).topology ε := fun i =>
  (orderOneFromLinear (G (d.shape.size i)) (D (d.shape.size i)) ε).obj (A i)

/-- The covered order condition is the ordinary order condition of the transported
segments. -/
theorem orderOneMultisegment_order_iff :
    d.IsPrecedenceOrdered ↔
      (orderOneLinearData F).IsPrecedenceOrdered (orderOneMultisegmentLinear d) := by
  constructor <;> intro h i j hij hp
  · exact h i j hij ((orderOneWeaklyPrecedes_iff (d.segments i) (d.segments j)).2 hp)
  · exact h i j hij ((orderOneWeaklyPrecedes_iff (d.segments i) (d.segments j)).1 hp)

set_option backward.isDefEq.respectTransparency.types false in
/-- Projection transport carries the covered product of irreducible blocks to the
ordinary product of the transported blocks. -/
theorem orderOneMultisegment_induced_iso (h : 0 < d.length)
    (π : ∀ i : Fin d.length,
      KPGenuineSmoothRep.{u, u} (G (d.shape.size i)) (D (d.shape.size i)).topology ε)
    (hirr : ∀ i, letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle d.shape (fun i => K (d.shape.size i)) H c) (G r)
      (MonoidHom.id (rootsOfUnity 1 F)) (BlockShape.leviEmbedding d.shape F))
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε d.shape)
    (ht : IsGenuineMetaplecticTensorProduct d.shape 1 (G r) hn (D r) ε
      (fun i => K (d.shape.size i)) H c m hA (fun i => D (d.shape.size i)) h π ω τ) :
    Nonempty ((orderOneToLinear (G r) (D r) ε).obj
        ((kpNormalizedInduction (G r) (D r) hn ε d.shape).obj τ) ≅
      (orderOneMultisegmentDatum d (orderOneMultisegmentTransport d π)).induced) :=
  orderOneInduction_iso_product d.shape h m π hirr ω τ ht

set_option backward.isDefEq.respectTransparency.types false in
/-- Covered lifts of irreducible ordinary blocks realize the ordinary product by a covered
product, for the central character of some metaplectic tensor product. -/
theorem orderOneMultisegment_realize (h : 0 < d.length) (A : OrderOneMultisegmentBlocks d)
    (hA₀ : ∀ i, (A i).IsIrreducible) :
    ∃ (m : NormalizedTwoCocycle.MapData
        (blockLeviCocycle d.shape (fun i => K (d.shape.size i)) H c) (G r)
        (MonoidHom.id (rootsOfUnity 1 F)) (BlockShape.leviEmbedding d.shape F))
      (τ : KPGenuineLeviSmoothRep.{u, u} (G r) (D r).topology ε d.shape)
      (χ : Subgroup.center (G r).Extension →* ℂˣ),
      IsGenuineMetaplecticTensorProduct d.shape 1 (G r) hn (D r) ε
        (fun i => K (d.shape.size i)) H c m hA (fun i => D (d.shape.size i)) h
        (orderOneMultisegmentLift d A) χ τ ∧
      Nonempty ((orderOneToLinear (G r) (D r) ε).obj
          ((kpNormalizedInduction (G r) (D r) hn ε d.shape).obj τ) ≅
        (orderOneMultisegmentDatum d A).induced) := by
  let π := orderOneMultisegmentLift d A
  have hπ (i : Fin d.length) : letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible :=
    (orderOneToLinear_isIrreducible_iff (G (d.shape.size i)) (D (d.shape.size i)) ε (π i)).1
      (SmoothRep.isIrreducible_of_iso
        (orderOneLinearRoundTrip (G (d.shape.size i)) (D (d.shape.size i)) ε (A i)).symm (hA₀ i))
  obtain ⟨m, τ, χ, ht⟩ := exists_orderOneMetaplecticTensor d.shape (G r) (D r) ε hn hA
    (fun i => K (d.shape.size i)) H c (fun i => D (d.shape.size i)) h π hπ
  obtain ⟨j⟩ := orderOneMultisegment_induced_iso d h π hπ m χ τ ht
  let e : orderOneMultisegmentTransport d π ≅ A := Pi.isoMk fun i =>
    orderOneLinearRoundTrip (G (d.shape.size i)) (D (d.shape.size i)) ε (A i)
  exact ⟨m, τ, χ, ht, ⟨j ≪≫ ((orderOneLinearData F).normalizedProductInductionFunctor
    (orderOneMultisegmentDatum d A).shape).mapIso e⟩⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
/-- In positive length, the covered Zelevinsky relation for `ω` is the ordinary one for the
transported segments. -/
theorem orderOneMultisegment_socle (h : 0 < d.length) (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hX : letI := (D r).topology;
      HasScalarCharacter X.obj.representation (Subgroup.center (G r).Extension).subtype ω) :
    d.IsZelevinskySocle ω X ↔ ∃ blocks : OrderOneMultisegmentBlocks d,
      (orderOneMultisegmentDatum d blocks).IsZelevinskySocle
        ((orderOneToLinear (G r) (D r) ε).obj X) := by
  let := (D r).topology
  constructor
  · rintro ⟨ho, Q, hQ, hS⟩
    rcases hQ with ⟨_, π, hπ, m, τ, ht, ⟨jQ⟩⟩ | ⟨h₀, _, _⟩
    · have hblocks (i : Fin d.length) :
          (letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible) ∧
            (orderOneLinearData F).IsSegmentSocle (orderOneMultisegmentLinear d i)
              (orderOneMultisegmentTransport d π i) := by
        obtain ⟨χ, hχ⟩ := hπ i
        exact orderOneCuspidalSocle_transport (d.segments i) χ (π i) hχ
      obtain ⟨j⟩ := orderOneMultisegment_induced_iso d h π (fun i => (hblocks i).1) m ω τ ht
      exact ⟨orderOneMultisegmentTransport d π, (orderOneMultisegment_order_iff d).1 ho,
        fun i => (hblocks i).2, (orderOneConstituents_iff (G r) (D r) ε Q X _
          ((orderOneToLinear (G r) (D r) ε).mapIso jQ ≪≫ j)).1.mp hS⟩
    · omega
  · rintro ⟨A, ho, hA₀, hS⟩
    have hi (i : Fin d.length) : (A i).IsIrreducible := by
      obtain ⟨_, _, hs⟩ := hA₀ i
      exact hs.1
    obtain ⟨m, τ, χ, ht, ⟨j⟩⟩ := orderOneMultisegment_realize d h A hi
    let Q := (kpNormalizedInduction (G r) (D r) hn ε d.shape).obj τ
    have hS' := (orderOneConstituents_iff (G r) (D r) ε Q X _ j).1.mpr hS
    have hω := orderOneMetaplecticTensor_of_constituent d.shape (G r) (D r) ε hn hA
      (fun i => K (d.shape.size i)) H c (fun i => D (d.shape.size i)) h
      (orderOneMultisegmentLift d A) m τ χ ω ht X hX (Or.inl hS')
    exact ⟨(orderOneMultisegment_order_iff d).2 ho, Q,
      Or.inl ⟨h, orderOneMultisegmentLift d A,
        fun i => orderOneCuspidalSocle_lift (d.segments i) (A i) (hA₀ i), m, τ, hω,
        ⟨Iso.refl Q⟩⟩, hS'⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
/-- In positive length, the covered Langlands relation for `ω` is the ordinary one for the
transported segments. -/
theorem orderOneMultisegment_head (h : 0 < d.length) (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hX : letI := (D r).topology;
      HasScalarCharacter X.obj.representation (Subgroup.center (G r).Extension).subtype ω) :
    d.IsLanglandsHead ω X ↔ ∃ blocks : OrderOneMultisegmentBlocks d,
      (orderOneMultisegmentDatum d blocks).IsPrecedenceOrdered ∧
      (∀ i : Fin d.length,
        (orderOneLinearData F).IsSegmentHead (orderOneMultisegmentLinear d i) (blocks i)) ∧
      IsIrreducibleHead (orderOneMultisegmentDatum d blocks).induced.representation
        ((orderOneToLinear (G r) (D r) ε).obj X).representation := by
  let := (D r).topology
  constructor
  · rintro ⟨ho, Q, hQ, hS⟩
    rcases hQ with ⟨_, π, hπ, m, τ, ht, ⟨jQ⟩⟩ | ⟨h₀, _, _⟩
    · have hblocks (i : Fin d.length) :
          (letI := (D (d.shape.size i)).topology; (π i).obj.IsIrreducible) ∧
            (orderOneLinearData F).IsSegmentHead (orderOneMultisegmentLinear d i)
              (orderOneMultisegmentTransport d π i) := by
        obtain ⟨χ, hχ⟩ := hπ i
        exact orderOneCuspidalHead_transport (d.segments i) χ (π i) hχ
      obtain ⟨j⟩ := orderOneMultisegment_induced_iso d h π (fun i => (hblocks i).1) m ω τ ht
      exact ⟨orderOneMultisegmentTransport d π, (orderOneMultisegment_order_iff d).1 ho,
        fun i => (hblocks i).2, (orderOneConstituents_iff (G r) (D r) ε Q X _
          ((orderOneToLinear (G r) (D r) ε).mapIso jQ ≪≫ j)).2.mp hS⟩
    · omega
  · rintro ⟨A, ho, hA₀, hS⟩
    have hi (i : Fin d.length) : (A i).IsIrreducible := by
      obtain ⟨_, _, hs⟩ := hA₀ i
      exact hs.1
    obtain ⟨m, τ, χ, ht, ⟨j⟩⟩ := orderOneMultisegment_realize d h A hi
    let Q := (kpNormalizedInduction (G r) (D r) hn ε d.shape).obj τ
    have hS' := (orderOneConstituents_iff (G r) (D r) ε Q X _ j).2.mpr hS
    have hω := orderOneMetaplecticTensor_of_constituent d.shape (G r) (D r) ε hn hA
      (fun i => K (d.shape.size i)) H c (fun i => D (d.shape.size i)) h
      (orderOneMultisegmentLift d A) m τ χ ω ht X hX (Or.inr hS')
    exact ⟨(orderOneMultisegment_order_iff d).2 ho, Q,
      Or.inl ⟨h, orderOneMultisegmentLift d A,
        fun i => orderOneCuspidalHead_lift (d.segments i) (A i) (hA₀ i), m, τ, hω,
        ⟨Iso.refl Q⟩⟩, hS'⟩

end Products

/-- An irreducible representation is its own strong socle, witnessed by the identity. -/
private theorem isIrreducibleSocle_self' {J : Type*} [Group J] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ J V) (hρ : ρ.IsIrreducible) : IsIrreducibleSocle ρ ρ := by
  let := hρ
  refine ⟨hρ, Representation.IntertwiningMap.id ρ, Function.injective_id, ?_⟩
  intro W _ _ π hπ j hj
  let := hπ
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ J) π.asModule
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hj₀ : j ≠ 0 := by
    intro h₀
    exact hw (hj (by rw [h₀]; rfl))
  have hs := (Representation.IsIrreducible.surjective_or_eq_zero j).resolve_right hj₀
  rw [LinearMap.range_eq_top.mpr hs]
  exact (LinearMap.range_eq_top.mpr Function.surjective_id).symm

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
/-- For the empty enumeration both covered relations and both ordinary relations hold
exactly for irreducible representations, which are lines over the trivial group. -/
theorem orderOneMultisegment_zero {r : ℕ} (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (h : d.length = 0) (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hX : letI := (D r).topology;
      HasScalarCharacter X.obj.representation (Subgroup.center (G r).Extension).subtype ω) :
    (d.IsZelevinskySocle ω X ↔ ∃ blocks : OrderOneMultisegmentBlocks d,
      (orderOneMultisegmentDatum d blocks).IsZelevinskySocle
        ((orderOneToLinear (G r) (D r) ε).obj X)) ∧
    (d.IsLanglandsHead ω X ↔ ∃ blocks : OrderOneMultisegmentBlocks d,
      (orderOneMultisegmentDatum d blocks).IsPrecedenceOrdered ∧
      (∀ i : Fin d.length,
        (orderOneLinearData F).IsSegmentHead (orderOneMultisegmentLinear d i) (blocks i)) ∧
      IsIrreducibleHead (orderOneMultisegmentDatum d blocks).induced.representation
        ((orderOneToLinear (G r) (D r) ε).obj X).representation) := by
  have hE : IsEmpty (Fin d.length) := ⟨fun i => by have := i.isLt; omega⟩
  have hr : r = 0 := by
    rw [← d.degree_sum, Finset.univ_eq_empty, Finset.sum_empty]
  subst hr
  let := (D 0).topology
  let X₀ := (orderOneToLinear (G 0) (D 0) ε).obj X
  let A : OrderOneMultisegmentBlocks d := fun i => hE.elim i
  let datum := orderOneMultisegmentDatum d A
  have hd : d.IsPrecedenceOrdered := fun i => hE.elim i
  have hlin : datum.IsPrecedenceOrdered := (orderOneMultisegment_order_iff d).1 hd
  have hrank (hi : X₀.IsIrreducible) : Module.finrank ℂ X₀ = 1 :=
    AllFieldBZ.Classification.SegmentProductRankZero.finrank_one_of_irreducible
      (T := orderOneLinearData F) X₀ hi
  have hiso (hi : X₀.IsIrreducible) : Nonempty (datum.induced ≅ X₀) := by
    have hf := hrank hi
    let : Module.Finite ℂ X₀ := Module.finite_of_finrank_pos (by rw [hf]; exact one_pos)
    let e := AllFieldBZ.Classification.SegmentProductRankZero.zeroDatumLineEquiv datum
    let e' : ℂ ≃ₗ[ℂ] X₀ := LinearEquiv.ofFinrankEq ℂ X₀ (by rw [Module.finrank_self, hf])
    let : Subsingleton (GeneralLinear 0 F) := GeneralLinear.subsingleton_of_rank_eq_zero rfl
    refine ⟨SmoothRep.mkIso (Representation.Equiv.mk (e.trans e') (fun g => ?_))⟩
    rw [Subsingleton.elim g 1, map_one, map_one]
    rfl
  have hSocleLinear (hi : X₀.IsIrreducible) : datum.IsZelevinskySocle X₀ := by
    obtain ⟨j⟩ := hiso hi
    exact ⟨hlin, fun i => hE.elim i,
      IsIrreducibleSocle.of_equiv (SmoothRep.equivOfIso j.symm)
        (isIrreducibleSocle_self' X₀.representation hi)⟩
  have hHeadLinear (hi : X₀.IsIrreducible) :
      IsIrreducibleHead datum.induced.representation X₀.representation := by
    obtain ⟨j⟩ := hiso hi
    exact IsIrreducibleHead.of_equiv (SmoothRep.equivOfIso j.symm)
      (isIrreducibleHead_self X₀.representation hi)
  have hdim (hi : X₀.IsIrreducible) : Module.rank ℂ X.obj = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.2 (hrank hi)
  have hirr := orderOneToLinear_isIrreducible_iff (G 0) (D 0) ε X
  constructor
  · constructor
    · rintro ⟨_, _, _, hs⟩
      exact ⟨A, hSocleLinear (hirr.2 hs.1)⟩
    · rintro ⟨_, _, _, hs⟩
      exact ⟨hd, X, Or.inr ⟨h, hdim hs.1, hX⟩, isIrreducibleSocle_self' _ (hirr.1 hs.1)⟩
  · constructor
    · rintro ⟨_, _, _, hs⟩
      exact ⟨A, hlin, fun i => hE.elim i, hHeadLinear (hirr.2 hs.1)⟩
    · rintro ⟨_, _, _, hs⟩
      exact ⟨hd, X, Or.inr ⟨h, hdim hs.1, hX⟩, isIrreducibleHead_self _ (hirr.1 hs.1)⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Both classification relations for `ω` agree with the ordinary ones for the transported
segments, by `orderOneMultisegment_zero` in length zero and by `orderOneMultisegment_socle`
and `orderOneMultisegment_head` in positive length. -/
theorem orderOneMultisegment_relations {r : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (hX : letI := (D r).topology;
      HasScalarCharacter X.obj.representation (Subgroup.center (G r).Extension).subtype ω) :
    (d.IsZelevinskySocle ω X ↔ ∃ blocks : OrderOneMultisegmentBlocks d,
      (orderOneMultisegmentDatum d blocks).IsZelevinskySocle
        ((orderOneToLinear (G r) (D r) ε).obj X)) ∧
    (d.IsLanglandsHead ω X ↔ ∃ blocks : OrderOneMultisegmentBlocks d,
      (orderOneMultisegmentDatum d blocks).IsPrecedenceOrdered ∧
      (∀ i : Fin d.length,
        (orderOneLinearData F).IsSegmentHead (orderOneMultisegmentLinear d i) (blocks i)) ∧
      IsIrreducibleHead (orderOneMultisegmentDatum d blocks).induced.representation
        ((orderOneToLinear (G r) (D r) ε).obj X).representation) := by
  by_cases h : d.length = 0
  · exact orderOneMultisegment_zero d h ω X hX
  · have hp : 0 < d.length := Nat.pos_of_ne_zero h
    exact ⟨orderOneMultisegment_socle d hp ω X hX, orderOneMultisegment_head d hp ω X hX⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- `OrderOneMultisegmentComparison` for every enumeration, with the ordinary beginnings
`orderOneCuspidalFirst`. The relations are matched one existential witness at a time. -/
theorem orderOneMultisegmentComparison {r : ℕ}
    (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r) :
    OrderOneMultisegmentComparison hn hA K H c D ε d := by
  unfold OrderOneMultisegmentComparison
  intro F₀ T G' rank
  refine ⟨fun i => orderOneCuspidalFirst (F := F) (d.segments i),
    fun i => orderOneCuspidalFirst_iso (d.segments i), ?_⟩
  intro segments BlockFamily
  refine ⟨orderOneMultisegment_order_iff d, ?_⟩
  intro ω X hX
  have key := orderOneMultisegment_relations d ω X hX
  refine ⟨⟨fun hz => ?_, fun hz => ?_⟩, ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · obtain ⟨b, hb⟩ := key.1.1 hz
    refine ⟨b, ?_⟩
    exact hb
  · obtain ⟨b, hb⟩ := hz
    refine key.1.2 ⟨b, ?_⟩
    exact hb
  · obtain ⟨b, hb⟩ := key.2.1 hz
    refine ⟨b, ?_⟩
    exact hb
  · obtain ⟨b, hb⟩ := hz
    refine key.2.2 ⟨b, ?_⟩
    exact hb

/-- **Degree-one multisegment comparison.** Beginning each ordinary segment at the
transport of the first member of the covered segment, the order condition and both
classification relations agree under projection transport. -/
theorem orderOneMultisegment : OrderOneMultisegmentStatement.{u} :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ d => orderOneMultisegmentComparison d

end Langlands.KazhdanPatterson
