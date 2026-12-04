import Langlands.Covering.KazhdanPatterson.OrderOneSegmentProof
import Langlands.AllFieldBZ.Representation.Classification.CuspidalIntegralTwistFreenessProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductDatum

/-! # Weak precedence of covered segments in degree one -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory GeneralLinear AllFieldBZ.LocalFieldPackage.TopologicalData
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

/-- The ordinary supercuspidal transport of the base of a degree-one cuspidal segment. -/
def orderOneCuspidalBase (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    SupercuspidalRep.{u, u} (F := F) (n := Δ.val.rank) :=
  orderOneBaseTransport (F := F) Δ.val.base Δ.property.1.1 Δ.property.1.2

/-- The ordinary beginning of a degree-one cuspidal segment. -/
def orderOneCuspidalFirst (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    SupercuspidalRep.{u, u} (F := F) (n := Δ.val.rank) :=
  orderOneSegmentFirst (F := F) Δ.val Δ.property.1.1 Δ.property.1.2

/-- The ordinary segment of a degree-one cuspidal segment. -/
def orderOneCuspidalLinear (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Segment.{u, u} (orderOneLinearData F) :=
  orderOneLinearSegment (F := F) Δ.val Δ.property.1.1 Δ.property.1.2

section Classes

variable (K H c D ε)

private abbrev RankedClass :=
  Σ r : ℕ, letI := (D r).topology; SmoothRep.IsoClass.{0, u, u} ℂ (G r).Extension

private def coverClassAt (r : ℕ) :
    SupercuspidalClass.{u, u} (F := F) (n := r) →
      (letI := (D r).topology; SmoothRep.IsoClass.{0, u, u} ℂ (G r).Extension) :=
  letI := (D r).topology
  let functor := orderOneFromLinear (G r) (D r) ε
  Quotient.map (fun A : SupercuspidalRep.{u, u} (F := F) (n := r) => (functor.obj A.obj).obj)
    (fun _ _ ⟨e⟩ => ⟨(genuineSmoothProperty (inl (G r)) ε).ι.mapIso
      (functor.mapIso ((supercuspidalProperty (F := F) (n := r)).ι.mapIso e))⟩)

private def coverClass (ρ : CuspidalDatum.{u, u} (orderOneLinearData F)) : RankedClass K H c D :=
  ⟨ρ.rank, coverClassAt K H c D ε ρ.rank ρ.cls⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem coverClassAt_injective (r : ℕ) : Function.Injective (coverClassAt K H c D ε r) := by
  let := (D r).topology
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro A B h
  let fromLinear := orderOneFromLinear (G r) (D r) ε
  let toLinear := orderOneToLinear (G r) (D r) ε
  obtain ⟨j⟩ := (SmoothRep.isoClass_eq_iff (fromLinear.obj A.obj).obj (fromLinear.obj B.obj).obj).1 h
  let j' := toLinear.mapIso (ObjectProperty.isoMk (genuineSmoothProperty (inl (G r)) ε) j)
  exact Quotient.sound ⟨SupercuspidalRep.isoMk
    ((orderOneLinearRoundTrip (G r) (D r) ε A.obj).symm ≪≫ j' ≪≫
      orderOneLinearRoundTrip (G r) (D r) ε B.obj)⟩

private theorem coverClass_injective : Function.Injective (coverClass K H c D ε) := by
  rintro ⟨r, hr, a⟩ ⟨s, hs, b⟩ h
  change (Sigma.mk r (coverClassAt K H c D ε r a) : RankedClass K H c D) =
    (Sigma.mk s (coverClassAt K H c D ε s b) : RankedClass K H c D) at h
  have hrs : r = s := congrArg Sigma.fst h
  subst s
  have hcls : coverClassAt K H c D ε r a = coverClassAt K H c D ε r b :=
    eq_of_heq (Sigma.mk.inj h).2
  cases coverClassAt_injective K H c D ε r hcls
  rfl

end Classes

private def memberClass (r : ℕ) (A : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε) :
    RankedClass K H c D :=
  letI := (D r).topology
  ⟨r, A.obj.isoClass⟩

set_option backward.isDefEq.respectTransparency.types false in
private theorem coverClass_member (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (i : Fin Δ.val.length) :
    coverClass K H c D ε ((orderOneCuspidalLinear (F := F) Δ).member i) =
      memberClass Δ.val.rank (Δ.val.member i) := by
  let r := Δ.val.rank
  let := (D r).topology
  let S := orderOneCuspidalLinear (F := F) Δ
  let A := (orderOneLinearData F).segmentFactor S (orderOneCuspidalFirst (F := F) Δ) i
  have hA₀ : (S.member i).IsRepresentedBy A := (orderOneLinearData F).segmentFactor_isRepresentedBy S rfl i
  change A.isoClass = (S.member i).cls at hA₀
  change (Sigma.mk r (coverClassAt K H c D ε r (S.member i).cls) : RankedClass K H c D) = _
  rw [← hA₀]
  let fromLinear := orderOneFromLinear (G r) (D r) ε
  let j := fromLinear.mapIso (orderOneSegmentFactorIso Δ.val Δ.property.1.1 Δ.property.1.2
    (orderOneSegment_exponent Δ) i) ≪≫
    orderOneGenuineRoundTrip (G r) (D r) ε (Δ.val.member i)
  exact congrArg (Sigma.mk r) ((SmoothRep.isoClass_eq_iff _ _).2
    ⟨(genuineSmoothProperty (inl (G r)) ε).ι.mapIso j⟩)

private theorem coverClass_support (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    coverClass K H c D ε '' (orderOneCuspidalLinear (F := F) Δ).support = Δ.val.support := by
  ext x
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨⟨i, hi⟩, (coverClass_member Δ ⟨i, hi⟩).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, ⟨i, i.isLt, rfl⟩, coverClass_member Δ i⟩

private theorem support_eq_iff_linear (Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Δ.val.support = Γ.val.support ↔
      (orderOneCuspidalLinear (F := F) Δ).support = (orderOneCuspidalLinear (F := F) Γ).support := by
  rw [← coverClass_support Δ, ← coverClass_support Γ, Set.image_eq_image (coverClass_injective K H c D ε)]

private theorem support_subset_iff_linear (Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Δ.val.support ⊆ Γ.val.support ↔
      (orderOneCuspidalLinear (F := F) Δ).support ⊆ (orderOneCuspidalLinear (F := F) Γ).support := by
  rw [← coverClass_support Δ, ← coverClass_support Γ,
    Set.image_subset_image_iff (coverClass_injective K H c D ε)]

private def baseDatum (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) : CuspidalDatum.{u, u} (orderOneLinearData F) :=
  ⟨Δ.val.rank, Δ.val.rank_pos, (orderOneCuspidalBase (F := F) Δ).isoClass⟩

private theorem linearCoordinates (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    (orderOneCuspidalLinear (F := F) Δ).HasIntegralCoordinates (baseDatum Δ)
      Δ.val.start (Δ.val.start + Δ.val.length - 1) := ⟨rfl, rfl⟩

private theorem interval_base (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (a : ℤ) (l : ℕ) (hl : 0 < l) :
    (orderOneCuspidalLinear (F := F) (Δ.interval a l hl)).base = (baseDatum Δ).twist (a : ℝ) := rfl

private theorem segment_eq_of_base_length {Δ Γ : Segment.{u, u} (orderOneLinearData F)}
    (hB : Δ.base = Γ.base) (hL : Δ.length = Γ.length) : Δ = Γ := by
  cases Δ
  cases Γ
  simp_all

private def twisted {r : ℕ} (X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε) (s : ℝ) :
    KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε :=
  letI := (D r).topology
  (kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
    (projection_inl (G r)) ε s).obj X

private theorem twistedRankedClass_eq {r s : ℕ}
    (X : KPGenuineSmoothRep.{u, u} (G r) (D r).topology ε)
    (Y : KPGenuineSmoothRep.{u, u} (G s) (D s).topology ε)
    (hr : r = s)
    (h : letI := (D s).topology;
      Nonempty ((Eq.ndrec (motive := fun k => KPGenuineSmoothRep.{u, u} (G k) (D k).topology ε)
        X hr) ≅ Y)) (a : ℝ) :
    memberClass r (twisted X a) = memberClass s (twisted Y a) := by
  subst s
  let := (D r).topology
  obtain ⟨j⟩ := h
  let j' := (kpRealPowerTwist (inl (G r)) (projection (G r)) (D r).continuous_projection
    (projection_inl (G r)) ε a).mapIso j
  exact congrArg (Sigma.mk r) ((SmoothRep.isoClass_eq_iff _ _).2
    ⟨(genuineSmoothProperty (inl (G r)) ε).ι.mapIso j'⟩)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 650000 in
private theorem support_eq_of_weakEquivalence (Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (h : Δ.IsWeaklyEquivalent Γ) : Δ.val.support = Γ.val.support := by
  obtain ⟨Δ', Γ', hr, hΔ, hΓ, hstart, hlength, hb⟩ := h
  rw [← hΔ, ← hΓ]
  have he (i : ℕ) : memberClass Δ'.val.rank (Δ'.val.member i) =
      memberClass Γ'.val.rank (Γ'.val.member i) := by
    change memberClass _ (twisted Δ'.val.base (Δ'.val.exponent * ((Δ'.val.start : ℝ) + i))) =
      memberClass _ (twisted Γ'.val.base (Γ'.val.exponent * ((Γ'.val.start : ℝ) + i)))
    rw [orderOneSegment_exponent Δ', orderOneSegment_exponent Γ', one_mul, one_mul, hstart]
    exact twistedRankedClass_eq Δ'.val.base Γ'.val.base hr
      ((isKPWeaklyEquivalent_one_iff _ _ ε _ _).1 hb) _
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, hlength ▸ i.isLt⟩, (he i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, hlength.symm ▸ i.isLt⟩, he i⟩

private theorem weakEquivalence_refl (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) : Δ.IsWeaklyEquivalent Δ := by
  refine ⟨Δ, Δ, rfl, rfl, rfl, rfl, rfl, ?_⟩
  let := (D Δ.val.rank).topology
  exact (isKPWeaklyEquivalent_one_iff _ _ ε Δ.val.base Δ.val.base).2 ⟨Iso.refl _⟩

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
private theorem linear_precedes_of_covered_precedes (Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (h : Δ.Precedes Γ) :
    (orderOneCuspidalLinear (F := F) Δ).Precedes (orderOneCuspidalLinear (F := F) Γ) := by
  let hfree : CuspidalIntegralTwistFreeness.{u, u} (orderOneLinearData F) := AllFieldBZ.Classification.cuspidalIntegralTwistFreeness (orderOneLinearData F)
  obtain ⟨⟨hΔΓ, hΓΔ, Ξ, hΞ⟩, Δ', a, l, hl, hΔ', hΓ', hlt, _, _⟩ := h
  let Γ' := Δ'.interval a l hl
  refine ⟨⟨fun h => hΔΓ ((support_subset_iff_linear Δ Γ).2 h),
    fun h => hΓΔ ((support_subset_iff_linear Γ Δ).2 h), orderOneCuspidalLinear (F := F) Ξ, ?_⟩, ?_⟩
  · apply (Set.image_eq_image (coverClass_injective K H c D ε)).1
    rw [Set.image_union, coverClass_support, coverClass_support, coverClass_support]
    exact hΞ
  · have h₁ := Segment.eq_of_support_eq hfree ((support_eq_iff_linear Δ' Δ).1 hΔ')
    have h₂ := Segment.eq_of_support_eq hfree ((support_eq_iff_linear Γ' Γ).1 hΓ')
    let k := (a - Δ'.val.start).toNat
    have hk : (k : ℤ) = a - Δ'.val.start := Int.toNat_of_nonneg (by omega)
    refine ⟨k, by omega, ?_⟩
    rw [← h₁, ← h₂, interval_base]
    have hk' : (k : ℝ) = ((a - Δ'.val.start : ℤ) : ℝ) := by exact_mod_cast hk
    change (baseDatum Δ').twist (a : ℝ) =
      ((baseDatum Δ').twist (Δ'.val.start : ℝ)).twist (k : ℝ)
    rw [CuspidalDatum.twist_twist, hk', Int.cast_sub, sub_add_cancel]

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1000000 in
private theorem covered_precedes_of_linear_precedes (Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    (h : (orderOneCuspidalLinear (F := F) Δ).Precedes (orderOneCuspidalLinear (F := F) Γ)) : Δ.Precedes Γ := by
  let hfree : CuspidalIntegralTwistFreeness.{u, u} (orderOneLinearData F) := AllFieldBZ.Classification.cuspidalIntegralTwistFreeness (orderOneLinearData F)
  obtain ⟨⟨hΔΓ, hΓΔ, Ξ, hΞ⟩, k, hk, hbase⟩ := h
  let ρ := baseDatum Δ
  let a := Δ.val.start
  let b := a + (k : ℤ)
  let Γ' := Δ.interval b Γ.val.length Γ.val.length_pos
  have hb : (orderOneCuspidalLinear (F := F) Γ).base = ρ.twist (b : ℝ) := by
    change (orderOneCuspidalLinear (F := F) Γ).base = ρ.twist ((a + (k : ℤ) : ℤ) : ℝ)
    rw [hbase, (linearCoordinates Δ).1, CuspidalDatum.twist_twist, Int.cast_add, Int.cast_natCast, add_comm]
  have hΓ' : orderOneCuspidalLinear (F := F) Γ' = orderOneCuspidalLinear (F := F) Γ :=
    segment_eq_of_base_length ((interval_base Δ b _ _).trans hb.symm) rfl
  have hΔcoord := linearCoordinates Δ
  have hΓcoord : (orderOneCuspidalLinear (F := F) Γ).HasIntegralCoordinates ρ b (b + Γ.val.length - 1) := ⟨hb, rfl⟩
  have hm : Ξ.base ∈ (orderOneCuspidalLinear (F := F) Δ).support ∪ (orderOneCuspidalLinear (F := F) Γ).support :=
    hΞ ▸ Ξ.base_mem_support
  obtain ⟨s, hs⟩ : ∃ s : ℤ, Ξ.base = ρ.twist (s : ℝ) := by
    rcases hm with hm | hm
    · obtain ⟨s, _, _, hs⟩ := hΔcoord.mem_support_iff.1 hm
      exact ⟨s, hs.symm⟩
    · obtain ⟨s, _, _, hs⟩ := hΓcoord.mem_support_iff.1 hm
      exact ⟨s, hs.symm⟩
  let Ξ' := Δ.interval s Ξ.length Ξ.length_pos
  have hΞ' : orderOneCuspidalLinear (F := F) Ξ' = Ξ :=
    segment_eq_of_base_length ((interval_base Δ s _ _).trans hs.symm) rfl
  have hΞcoord : Ξ.HasIntegralCoordinates ρ s (s + Ξ.length - 1) := ⟨hs, rfl⟩
  have hab : a < b := by omega
  have hends : a + (Δ.val.length : ℤ) < b + (Γ.val.length : ℤ) := by
    by_contra! h
    exact hΓΔ ((hΓcoord.support_subset_iff hfree hΔcoord).2 ⟨hab.le, by omega⟩)
  have hnoGap : b ≤ a + (Δ.val.length : ℤ) := by
    let t := a + (Δ.val.length : ℤ)
    by_contra! ht
    have haΞ : ρ.twist (a : ℝ) ∈ Ξ.support := by
      rw [hΞ]
      exact Or.inl (hΔcoord.1 ▸ (orderOneCuspidalLinear (F := F) Δ).base_mem_support)
    have hbΞ : ρ.twist (b : ℝ) ∈ Ξ.support := by
      rw [hΞ]
      exact Or.inr (hb ▸ (orderOneCuspidalLinear (F := F) Γ).base_mem_support)
    have haBounds := (hΞcoord.twist_mem_support_iff hfree).1 haΞ
    have hbBounds := (hΞcoord.twist_mem_support_iff hfree).1 hbΞ
    have htΞ : ρ.twist (t : ℝ) ∈ Ξ.support :=
      (hΞcoord.twist_mem_support_iff hfree).2 ⟨by omega, by omega⟩
    rw [hΞ] at htΞ
    rcases htΞ with htΔ | htΓ
    · have h := (hΔcoord.twist_mem_support_iff hfree).1 htΔ
      omega
    · have h := (hΓcoord.twist_mem_support_iff hfree).1 htΓ
      omega
  refine ⟨⟨fun h => hΔΓ ((support_subset_iff_linear Δ Γ).1 h),
    fun h => hΓΔ ((support_subset_iff_linear Γ Δ).1 h), Ξ', ?_⟩,
    Δ, b, Γ.val.length, Γ.val.length_pos, rfl,
    (support_eq_iff_linear Γ' Γ).2 (congrArg Segment.support hΓ'), hab, hends, hnoGap⟩
  rw [← coverClass_support Ξ', hΞ', hΞ, Set.image_union, coverClass_support, coverClass_support]

/-- Weak precedence in degree one agrees with precedence of the transported intervals. -/
theorem orderOneWeaklyPrecedes_iff (Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    Δ.WeaklyPrecedes Γ ↔ (orderOneCuspidalLinear (F := F) Δ).Precedes (orderOneCuspidalLinear (F := F) Γ) := by
  constructor
  · rintro ⟨Δ', hΔ, hprec⟩
    have he := Segment.eq_of_support_eq (AllFieldBZ.Classification.cuspidalIntegralTwistFreeness (orderOneLinearData F))
      ((support_eq_iff_linear Δ Δ').1 (support_eq_of_weakEquivalence Δ Δ' hΔ))
    rw [he]
    exact linear_precedes_of_covered_precedes Δ' Γ hprec
  · intro h
    exact ⟨Δ, weakEquivalence_refl Δ, covered_precedes_of_linear_precedes Δ Γ h⟩

end Langlands.KazhdanPatterson
