import Langlands.Covering.KazhdanPatterson.KPMultisegmentDualOrdering
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProduct
import Langlands.Covering.KazhdanPatterson.KPTensorCentralCharacterDuality

/-! # Compatibility of inverse characters with contragredient multisegments -/

noncomputable section

namespace Langlands.KazhdanPatterson.KPMultisegmentOrdering

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}
  (d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r)

local notation "σ" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem compatible_at_comparison_dual_iff
    (ω : Subgroup.center (σ r).Extension →* ℂˣ) (h : 0 < d.length)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle d.cuspidalShape
      (fun i => K (d.cuspidalShape.size i)) H c) (σ r) (MonoidHom.id (rootsOfUnity n F))
      (d.cuspidalShape.leviEmbedding F)) :
    letI := (D r).topology
    let B := d.cuspidalShape
    let κ := fun i : Fin B.length => K (B.size i)
    let Dᵢ := fun i : Fin B.length => D (B.size i)
    let IsCompatibleWith (ε' : FaithfulCoefficientCharacter (rootsOfUnity n F)) (π : ∀ i : Fin B.length,
        letI := (Dᵢ i).topology; GenuineSmoothRep.{u, u, u} (inl (σ (B.size i))) ε')
        (ω' : Subgroup.center (σ r).Extension →* ℂˣ) :=
      CentralCharacterCompatible (coveredLeviAmbientCenter B (σ r))
        (coveredLeviPowerSubgroup B n (σ r)) (coveredLeviCenterCharacter B (σ r) ω')
        (coveredLeviBlockPowerTensor B n (σ r) hn (D r) ε' κ H c m hA Dᵢ
          (d.cuspidalShape_length_pos h) π).obj.representation
    IsCompatibleWith ε.inverse d.contragredient.cuspidalFactors ω⁻¹ ↔
      IsCompatibleWith ε d.cuspidalFactors ω := by
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  let B := d.cuspidalShape
  let κ (i : Fin B.length) := K (B.size i)
  let Dᵢ (i : Fin B.length) := D (B.size i)
  let hB := d.cuspidalShape_length_pos h
  let π := d.cuspidalFactors
  have ha (j : Fin B.length) : letI := (Dᵢ j).topology; (π j).obj.IsAdmissible :=
    (d.segments (d.cuspidalIndex j).1).val.member_isAdmissible (d.cuspidalIndex j).2
      (d.segments (d.cuspidalIndex j).1).base_isAdmissible
  let πv := kpBlockContragredient B ε κ H c Dᵢ π
  let Δv (i : Fin d.length) := (d.segments i).contragredient.val
  let t (i : Fin d.length) (j : Fin (d.segments i).val.length) :=
    (Δv i).exponent * (((Δv i).start : ℝ) + (j.val : ℝ))
  let a (j : Fin B.length) := t (d.cuspidalIndex j).1 (d.cuspidalIndex j).2 -
    t (d.cuspidalIndex j).1 (d.cuspidalIndex j).2.rev
  have hsum : ∑ j : Fin B.length, (B.size j : ℝ) * a j = 0 := by
    let w (p : (i : Fin d.length) × Fin (d.segments i).val.length) :=
      ((d.segments p.1).val.rank : ℝ) * (t p.1 p.2 - t p.1 p.2.rev)
    change (∑ j, w (d.cuspidalIndex j)) = 0
    rw [Equiv.sum_comp d.cuspidalIndex w, Fintype.sum_sigma]
    apply Finset.sum_eq_zero
    intro i _
    simp only [w, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hrev : (∑ x, t i (Fin.rev x)) = ∑ x, t i x := Equiv.sum_comp Fin.revPerm (t i)
    rw [hrev, sub_self, mul_zero]
  let πa := kpBlockRealPowerTwist B ε.inverse κ H c Dᵢ πv a
  have e (k : Fin B.length) : letI := (Dᵢ k).topology; πa k ≅ d.contragredient.cuspidalFactors k := by
    let i := (d.cuspidalIndex k).1
    let j := (d.cuspidalIndex k).2
    let Δ := (d.segments i).val
    let _ : TopologicalSpace (σ Δ.rank).Extension := (D Δ.rank).topology
    let χ := kpRealPowerTwist (inl (σ Δ.rank)) (projection (σ Δ.rank))
      (D Δ.rank).continuous_projection (projection_inl (σ Δ.rank)) ε.inverse (a k)
    change χ.obj ((Δ.member j).contragredient) ≅ Δ.contragredient.member j
    exact χ.mapIso (Δ.memberContragredientIso j) ≪≫ Δ.contragredient.memberTwistIso j.rev j
  let E := SmoothRep.equivOfIso (coveredLeviBlockPowerTensorIso B n (σ r) hn (D r) ε.inverse
    κ H c m hA Dᵢ hB e)
  exact (Iff.intro (fun h' => h'.of_equiv E.symm) (fun h' => h'.of_equiv E)).trans
    ((coveredLeviBlockPowerTensor_realPowerTwist_compatible_iff B n (σ r) hn (D r) ε.inverse
      κ H c m hA Dᵢ hB πv a hsum ω⁻¹).trans
        (coveredLeviBlockPowerTensor_contragredient_compatible_iff B n (σ r) hn (D r) ε
          κ H c m hA Dᵢ hB π ha ω))

set_option maxHeartbeats 1000000 in
/-- The order-preserving dual enumeration is compatible with exactly the inverse
characters of the original enumeration. -/
theorem isCompatible_contragredient_iff (ω : Subgroup.center (σ r).Extension →* ℂˣ) :
    d.contragredient.IsCompatible ω⁻¹ ↔ d.IsCompatible ω := by
  unfold IsCompatible
  refine or_congr (exists_congr fun h => exists_congr fun m =>
    d.compatible_at_comparison_dual_iff ω h m) ?_
  simp only [contragredient, FaithfulCoefficientCharacter.inverse, MonoidHom.inv_apply, inv_inj]

/-- Compatibility for any enumeration of the dual supports follows from compatibility
invariance under weak equivalence at the inverse coefficient character. -/
theorem isCompatible_iff_of_isContragredient
    (ω : Subgroup.center (σ r).Extension →* ℂˣ)
    (hcompat : ∀ (d₁ d₂ : KPMultisegmentOrdering.{u, u} hn hA K H c D ε.inverse r)
      (χ : Subgroup.center (σ r).Extension →* ℂˣ), d₁.multisegment.IsWeaklyEquivalent d₂.multisegment →
        (d₁.IsCompatible χ ↔ d₂.IsCompatible χ))
    {d' : KPMultisegmentOrdering.{u, u} hn hA K H c D ε.inverse r}
    (h : d.multisegment.IsContragredient d'.multisegment) :
    d.IsCompatible ω ↔ d'.IsCompatible ω⁻¹ :=
  (d.isCompatible_contragredient_iff ω).symm.trans
    (hcompat d.contragredient d' ω⁻¹ (d.sameSegments_contragredient_of_isContragredient h).isWeaklyEquivalent)

end Langlands.KazhdanPatterson.KPMultisegmentOrdering
