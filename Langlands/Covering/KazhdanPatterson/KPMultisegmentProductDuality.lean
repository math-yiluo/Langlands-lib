import Langlands.Covering.KazhdanPatterson.KPMultisegmentDualOrdering
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProduct
import Langlands.Covering.KazhdanPatterson.KPSegmentContragredientProof
import Langlands.Covering.KazhdanPatterson.KPSegmentInductionDuality
import Langlands.Representation.Classification.AdmissibleConstituentDuality

/-! # Smooth duality for genuine multisegment products -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Classification
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "σ" => (fun s => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

/-- The irreducible socle of an ascending cuspidal segment induction is admissible. -/
theorem IsKPSegmentSocle.isAdmissible (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center (σ Δ.val.degree).Extension →* ℂˣ}
    {Z : KPGenuineSmoothRep.{u, u} (σ Δ.val.degree) (D Δ.val.degree).topology ε}
    (h : IsKPSegmentSocle hn hA K H c D ε Δ.val ω Z) :
    letI := (D Δ.val.degree).topology
    Z.obj.IsAdmissible := by
  let _ : TopologicalSpace (σ Δ.val.degree).Extension := (D Δ.val.degree).topology
  obtain ⟨m, τ, hτ, hsoc⟩ := h
  obtain ⟨_, j, hj, _⟩ := hsoc
  have hP := Δ.val.ascendingInduction_isAdmissible hn hA K H c D ε m ω τ Δ.base_isAdmissible hτ
  kp_expand_aux_proofs
  exact isAdmissible_of_injective j hj hP

/-- The irreducible head of an ascending cuspidal segment induction is admissible. -/
theorem IsKPSegmentHead.isAdmissible (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)
    {ω : Subgroup.center (σ Δ.val.degree).Extension →* ℂˣ}
    {L : KPGenuineSmoothRep.{u, u} (σ Δ.val.degree) (D Δ.val.degree).topology ε}
    (h : IsKPSegmentHead hn hA K H c D ε Δ.val ω L) :
    letI := (D Δ.val.degree).topology
    L.obj.IsAdmissible := by
  let _ : TopologicalSpace (σ Δ.val.degree).Extension := (D Δ.val.degree).topology
  let _ : IsTopologicalGroup (σ Δ.val.degree).Extension := (D Δ.val.degree).isTopologicalGroup
  obtain ⟨m, τ, hτ, hhead⟩ := h
  obtain ⟨_, q, hq, _⟩ := hhead
  have hP := Δ.val.ascendingInduction_isAdmissible hn hA K H c D ε m ω τ Δ.base_isAdmissible hτ
  have hG := kpCover_compactOpenCofinal (σ Δ.val.degree) (D Δ.val.degree)
  kp_expand_aux_proofs
  exact isAdmissible_of_surjective_coefficients hG q hq hP

namespace KPMultisegmentOrdering

variable {r : ℕ} {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonempty product of segment socles dualizes to the product of the dual
segment socles in the same order. -/
theorem IsSocleProduct.contragredient_of_pos {ω : Subgroup.center (σ r).Extension →* ℂˣ}
    {Q : KPGenuineSmoothRep.{u, u} (σ r) (D r).topology ε} (hd : 0 < d.length)
    (hseg : ∀ i, KPSegmentContragredientFormulas hn hA K H c D ε (d.segments i))
    (h : d.IsSocleProduct ω Q) :
    letI := (D r).topology
    letI := (D r).isTopologicalGroup
    d.contragredient.IsSocleProduct ω⁻¹ Q.contragredient ∧ Q.obj.IsAdmissible := by
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  let _ : IsTopologicalGroup (σ r).Extension := (D r).isTopologicalGroup
  rcases h with ⟨hpos, π, hπ, m, τ, hτ, ⟨e⟩⟩ | ⟨hz, _⟩
  · choose ωᵢ hωᵢ using hπ
    let B := d.shape
    let κ (i : Fin B.length) := K (B.size i)
    let Dᵢ (i : Fin B.length) := D (B.size i)
    have ha (i : Fin B.length) : letI := (Dᵢ i).topology; (π i).obj.IsAdmissible :=
      IsKPSegmentSocle.isAdmissible (d.segments i) (hωᵢ i)
    have hi (i : Fin B.length) : letI := (Dᵢ i).topology; (π i).obj.IsIrreducible := by
      obtain ⟨_, _, _, hirr, _⟩ := hωᵢ i
      exact hirr
    have hτv := IsGenuineMetaplecticTensorProduct.contragredient B n (σ r) hn (D r) ε
      κ H c m hA Dᵢ hpos π ha hi hτ
    have hτa := IsGenuineMetaplecticTensorProduct.isAdmissible B n (σ r) hn (D r) ε
      κ H c m hA Dᵢ hpos π ha hτ
    let E := (ObjectProperty.ι _).mapIso e
    let Ev : Q.contragredient ≅ ((kpNormalizedInduction (σ r) (D r) hn ε B).obj τ).contragredient :=
      ObjectProperty.isoMk _ (SmoothRep.contragredientIso E).symm
    have hp := kpNormalizedInduction_isAdmissible (σ r) (D r) hn ε B τ hτa
    have hv := kpNormalizedInductionContragredientIso (σ r) (D r) hn ε B τ hτa
    refine ⟨Or.inl ⟨hpos, kpBlockContragredient B ε κ H c Dᵢ π, ?_, m, τ.contragredient,
      hτv, ⟨Ev ≪≫ hv⟩⟩, isAdmissible_of_equiv (SmoothRep.equivOfIso E).symm hp⟩
    intro i
    let _ : TopologicalSpace (σ (B.size i)).Extension := (Dᵢ i).topology
    let _ : IsTopologicalGroup (σ (B.size i)).Extension := (Dᵢ i).isTopologicalGroup
    exact ⟨(ωᵢ i)⁻¹, ((hseg i).2 (ωᵢ i)).2.1 (π i) (hωᵢ i)⟩
  · omega

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonempty product of segment heads dualizes to the product of the dual
segment heads in the same order. -/
theorem IsCosocleProduct.contragredient_of_pos {ω : Subgroup.center (σ r).Extension →* ℂˣ}
    {Q : KPGenuineSmoothRep.{u, u} (σ r) (D r).topology ε} (hd : 0 < d.length)
    (hseg : ∀ i, KPSegmentContragredientFormulas hn hA K H c D ε (d.segments i))
    (h : d.IsCosocleProduct ω Q) :
    letI := (D r).topology
    letI := (D r).isTopologicalGroup
    d.contragredient.IsCosocleProduct ω⁻¹ Q.contragredient ∧ Q.obj.IsAdmissible := by
  let _ : TopologicalSpace (σ r).Extension := (D r).topology
  let _ : IsTopologicalGroup (σ r).Extension := (D r).isTopologicalGroup
  rcases h with ⟨hpos, π, hπ, m, τ, hτ, ⟨e⟩⟩ | ⟨hz, _⟩
  · choose ωᵢ hωᵢ using hπ
    let B := d.shape
    let κ (i : Fin B.length) := K (B.size i)
    let Dᵢ (i : Fin B.length) := D (B.size i)
    have ha (i : Fin B.length) : letI := (Dᵢ i).topology; (π i).obj.IsAdmissible :=
      IsKPSegmentHead.isAdmissible (d.segments i) (hωᵢ i)
    have hi (i : Fin B.length) : letI := (Dᵢ i).topology; (π i).obj.IsIrreducible := by
      obtain ⟨_, _, _, hirr, _⟩ := hωᵢ i
      exact hirr
    have hτv := IsGenuineMetaplecticTensorProduct.contragredient B n (σ r) hn (D r) ε
      κ H c m hA Dᵢ hpos π ha hi hτ
    have hτa := IsGenuineMetaplecticTensorProduct.isAdmissible B n (σ r) hn (D r) ε
      κ H c m hA Dᵢ hpos π ha hτ
    let E := (ObjectProperty.ι _).mapIso e
    let Ev : Q.contragredient ≅ ((kpNormalizedInduction (σ r) (D r) hn ε B).obj τ).contragredient :=
      ObjectProperty.isoMk _ (SmoothRep.contragredientIso E).symm
    have hp := kpNormalizedInduction_isAdmissible (σ r) (D r) hn ε B τ hτa
    have hv := kpNormalizedInductionContragredientIso (σ r) (D r) hn ε B τ hτa
    refine ⟨Or.inl ⟨hpos, kpBlockContragredient B ε κ H c Dᵢ π, ?_, m, τ.contragredient,
      hτv, ⟨Ev ≪≫ hv⟩⟩, isAdmissible_of_equiv (SmoothRep.equivOfIso E).symm hp⟩
    intro i
    let _ : TopologicalSpace (σ (B.size i)).Extension := (Dᵢ i).topology
    let _ : IsTopologicalGroup (σ (B.size i)).Extension := (Dᵢ i).isTopologicalGroup
    exact ⟨(ωᵢ i)⁻¹, ((hseg i).2 (ωᵢ i)).2.2 (π i) (hωᵢ i)⟩
  · omega

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
