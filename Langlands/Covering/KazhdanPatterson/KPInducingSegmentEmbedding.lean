import Langlands.Covering.KazhdanPatterson.KPInducingSegmentOrder
import Langlands.Covering.KazhdanPatterson.KPMultisegmentCosocleUniqueness
import Langlands.Covering.KazhdanPatterson.KPMultisegmentClassificationStatement

/-! # An embedding ordered by dual segment weights -/

noncomputable section

namespace Langlands.KazhdanPatterson.InducingScalar

open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε η : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

local notation "G" => (fun r : ℕ => CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c))

set_option maxHeartbeats 1500000 in
/-- Classify an irreducible dual, sort its inducing data, then dualize the quotient. -/
theorem ordered_embedding (hr : 0 < r) (hε : η.inverse = ε)
    (hc : KPMultisegmentClassificationAtRank.{u} hn hA K H c D η r)
    (hu : KPReducibilityExponentUnique hn hA K H c D η)
    (hu' : KPReducibilityExponentUnique hn hA K H c D ε)
    (hseg : ∀ Δ, KPSegmentContragredientFormulas.{u} hn hA K H c D η Δ)
    (a : Fˣ) (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1)
    (t : ℝ) (ht : 0 < t)
    (X : KPGenuineSmoothRep.{u,u} (G r) (D r).topology ε)
    (Y : KPGenuineSmoothRep.{u,u} (G r) (D r).topology η) :
    letI := (D r).topology
    letI := (D r).isTopologicalGroup
    Y.obj.IsIrreducible → (X.obj ≅ Y.contragredient.obj) →
    ∃ (d : KPMultisegmentOrdering.{u,u} hn hA K H c D ε r)
      (ω : Subgroup.center (G r).Extension →* ℂˣ)
      (P : KPGenuineSmoothRep.{u,u} (G r) (D r).topology ε),
      (Antitone fun i => weight a t (d.segments i)) ∧ d.IsCosocleProduct ω P ∧
      X.obj.IsSubrepresentation P.obj := by
  subst ε
  let : TopologicalSpace (G r).Extension := (D r).topology
  let : IsTopologicalGroup (G r).Extension := (D r).isTopologicalGroup
  intro hY eXY
  have hExp := KPReducibilityExponentUnique.exponent_eq_of_isBaseWeaklyEquivalent hu
  have hExp' := KPReducibilityExponentUnique.exponent_eq_of_isBaseWeaklyEquivalent hu'
  obtain ⟨-, hcompat, hex, hiso, -, hchar, -, -, hclass⟩ := hc
  obtain ⟨ω, hω⟩ := hchar Y hY
  obtain ⟨d, hd, hord, Q, hQ, hhead⟩ := hclass Y ω hY hω
  obtain ⟨d', hm, hord', hsorted⟩ := exists_order hu hExp' a ha t ht d.multisegment d.multisegment_degree
  have hweak : d.multisegment.IsWeaklyEquivalent d'.multisegment :=
    (KPMultisegment.isWeaklyEquivalent_iff_weakLabels_eq hExp _ _).mpr (by rw [hm])
  obtain ⟨P, hP⟩ := (hex d' ω hord' ((hcompat d d' ω hweak).mp hd)).2
  have hsame : d.multisegment.SameSegments d'.multisegment := by
    unfold KPMultisegment.SameSegments
    rw [hm]
  obtain ⟨e⟩ := (hiso d d' ω hord hord' hsame).2 Q P hQ hP
  let e' := (ObjectProperty.ι _).mapIso e
  have hhead' := Classification.IsIrreducibleHead.of_equiv (SmoothRep.equivOfIso e') hhead
  obtain ⟨hPv, hPa⟩ := hP.contragredient_of_pos (d'.length_pos_of_degree_pos hr)
    (fun i => hseg (d'.segments i))
  have hdual := hhead'.admissible_contragredient (kpCover_compactOpenCofinal (G r) (D r)) hPa
  obtain ⟨-, j, hj, -⟩ := hdual
  let E := SmoothRep.equivOfIso eXY
  exact ⟨d'.contragredient, ω⁻¹, P.contragredient, hsorted, hPv,
    SmoothRep.ofHom (j.comp E.toIntertwiningMap), hj.comp E.injective⟩

end Langlands.KazhdanPatterson.InducingScalar
