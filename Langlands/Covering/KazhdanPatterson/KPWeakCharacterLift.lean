import Langlands.Covering.KazhdanPatterson.KPCharacterLiftTransport
import Langlands.Covering.KazhdanPatterson.KPSegmentSingletonCommutation
import Langlands.Representation.Character.CharacterValueTransport
import Langlands.Representation.Classification.SegmentSocleDecreasingHead

/-! # Weak equivalence of genuine lifts and the head of a singleton segment -/

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open CuspidalSupport.LeviAdmissibility (oneBlock)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

section Weak

variable {r : ℕ} {K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c)))}

/-- A weak determinant twist contributes one at the corrected star map, since the projection
is an `n`-th power. Thus weakly equivalent genuine representations have the same lifts. -/
theorem IsKPCharacterLift.of_weak
    {L L' : KPGenuineSmoothRep.{0, 0} (K.pointwiseMul (determinantTwist H c)) D.topology ε}
    {W : Type} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (GeneralLinear r F) W}
    (hl : IsKPCharacterLift hn K H c D ε (letI := D.topology; L.obj.representation) π)
    (hw : letI := D.topology
      let σ := K.pointwiseMul (determinantTwist H c)
      IsKPWeaklyEquivalent (inl σ) (projection σ) D.continuous_projection (projection_inl σ)
        n hn ε L L') :
    IsKPCharacterLift hn K H c D ε (letI := D.topology; L'.obj.representation) π := by
  let σ := K.pointwiseMul (determinantTwist H c)
  let := D.topology
  let := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  obtain ⟨χ, hχ, ⟨e⟩⟩ := hw
  let Lχ := (kpDeterminantTwist (inl σ) (projection σ) D.continuous_projection
    (projection_inl σ) n hn ε χ hχ).obj L
  let η := kpDeterminantCharacter (projection σ) χ
  have hη := isOpen_ker_kpDeterminantCharacter (projection σ) D.continuous_projection n hn χ hχ
  have he : Lχ.obj.representation.Equiv L'.obj.representation :=
    SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e)
  refine IsKPCharacterLift.of_equiv_left ?_ he
  obtain ⟨hi, _, hπi, ha, hπ, hchar⟩ := hl
  have haχ := (isAdmissible_twist_iff η L.obj.representation hη).mpr ha
  refine ⟨(SmoothRep.isIrreducible_twist_iff η hη L.obj).mpr hi, Lχ.property, hπi, haχ, hπ,
    fun x hx => ?_⟩
  obtain ⟨a, b, hval, hb, heq⟩ := hchar x hx
  have hηx : η (kpTwistedStarMap hn K H c x) = 1 := by
    rw [kpDeterminantCharacter_apply, projection_kpTwistedStarMap, map_pow, map_pow, hχ]
  have hv := hval.twist η hη haχ
  rw [hηx, Units.val_one, one_mul] at hv
  exact ⟨a, b, hv, hb, heq⟩

end Weak

variable {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

/-- Transport a lift along an equality of ranks on the covering side. -/
theorem IsKPCharacterLift.rankCast {s t d : ℕ} (h : s = t) (hd : t = d)
    {L : KPFamilyRep K H c ε D s} {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (GeneralLinear d F) W}
    (hl : IsKPCharacterLift hn (K s) H c (D s) ε
      (letI := (D s).topology; L.obj.representation)
      (π.comp (GeneralLinear.reindex (finCongr (h.trans hd))).toMonoidHom)) :
    IsKPCharacterLift hn (K t) H c (D t) ε
      (letI := (D t).topology; (rankCastRep K H c ε D h L).obj.representation)
      (π.comp (GeneralLinear.reindex (finCongr hd)).toMonoidHom) := by
  subst t
  exact hl

variable [NeZero n]

/-- The irreducible head of a product with just one irreducible factor is weakly
 equivalent to that factor. -/
theorem KPProductCalculus.isKPWeaklyEquivalent_of_oneBlock_head
    (hcalc : KPProductCalculus hn hA K H c D ε) {d : ℕ} (hd : 0 < d)
    {π : KPFamilyRep K H c ε D d} (hπ : letI := (D d).topology; π.obj.IsIrreducible)
    {ω : Subgroup.center (𝒢 d).Extension →* ℂˣ} {I L : KPFamilyRep K H c ε D d}
    (hP : IsKPInducedProduct hn hA K H c D ε (oneBlock d hd) Nat.one_pos (fun _ => π) ω I)
    (hh : letI := (D d).topology
      Classification.IsIrreducibleHead I.obj.representation L.obj.representation) :
    letI := (D d).topology
    IsKPWeaklyEquivalent (inl (𝒢 d)) (projection (𝒢 d)) (D d).continuous_projection
      (projection_inl (𝒢 d)) n hn ε π L := by
  have hw := hcalc.isKPWeaklyEquivalent_of_oneBlock hd hπ hP
  have hi := kpGenuine_isIrreducible_of_isKPWeaklyEquivalent hw hπ
  let := (D d).topology
  obtain ⟨e⟩ := hh.nonempty_equiv_of_quotient hi (Representation.IntertwiningMap.id _)
    (fun v => ⟨v, rfl⟩)
  exact (isKPWeaklyEquivalent_equivalence _ _ _ _ _ _ _).trans hw
    (isKPWeaklyEquivalent_of_iso _ _ _ _ _ _ _ (ObjectProperty.isoMk _ (SmoothRep.mkIso e)))

set_option maxHeartbeats 1600000 in
/-- The irreducible head of a singleton segment is weakly equivalent to its member after
transport to the degree of the segment. -/
theorem KPProductCalculus.isKPWeaklyEquivalent_of_segmentHead_of_length_eq_one
    (hcalc : KPProductCalculus hn hA K H c D ε) (Δ : KPCuspidalSegment.{0, 0} hn hA K H c D ε)
    (h : Δ.val.length = 1) {ω : Subgroup.center (𝒢 Δ.val.degree).Extension →* ℂˣ}
    {L : KPFamilyRep K H c ε D Δ.val.degree} (hL : IsKPSegmentHead hn hA K H c D ε Δ.val ω L) :
    letI := (D Δ.val.degree).topology
    IsKPWeaklyEquivalent (inl (𝒢 Δ.val.degree)) (projection (𝒢 Δ.val.degree))
      (D Δ.val.degree).continuous_projection (projection_inl (𝒢 Δ.val.degree)) n hn ε
      (rankCastRep K H c ε D (Δ.rank_eq_degree_of_length_eq_one h) (Δ.val.member 0)) L := by
  have hrd := Δ.rank_eq_degree_of_length_eq_one h
  have hπ := rankCastRep_isIrreducible K H c ε D hrd _
    (KPSegment.member_isIrreducible Δ.val 0 Δ.property.1.1)
  have hS : Δ.val.shape = oneBlock Δ.val.degree Δ.val.degree_pos :=
    BlockShape.ext_of_size h fun _ => hrd
  have hα : HEq Δ.val.factors
      (fun _ : Fin 1 => rankCastRep K H c ε D hrd (Δ.val.member 0)) := by
    refine heq_const_of_eq_oneBlock Δ.val.degree_pos hS _ _ fun i => ?_
    have hi : (i : ℕ) = 0 := by
      have := i.isLt
      change (i : ℕ) < Δ.val.length at this
      omega
    exact (heq_of_eq ((KPSegment.factors_apply Δ.val i).trans
      (congrArg Δ.val.member hi))).trans (heq_rankCastRep K H c ε D hrd _).symm
  exact hcalc.isKPWeaklyEquivalent_of_oneBlock_head Δ.val.degree_pos hπ
    ((IsKPInducedProduct.of_isGenuineMetaplecticTensorProduct
      hL.choose_spec.choose_spec.1).of_shape_eq hS Nat.one_pos hα) hL.choose_spec.choose_spec.2

end Langlands.KazhdanPatterson
