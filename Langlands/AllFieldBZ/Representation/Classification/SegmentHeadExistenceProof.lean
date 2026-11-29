import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadExistenceStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleExistenceProof
import Langlands.AllFieldBZ.Representation.Classification.CuspidalProductContragredient
import Langlands.AllFieldBZ.Representation.Parabolic.NormalizedAdmissibilityProof
import Langlands.Representation.Smooth.Contragredient.ExactProof

/-! The unique socle of the induced smooth dual gives the special head. -/

noncomputable section

namespace Langlands.AllFieldBZ.Classification

open Langlands.GeneralLinear CategoryTheory
open LocalFieldPackage.TopologicalData
open CuspidalProductContragredient (dualDatum dualDatum_dualDatum dualRep dualRep_represents
  nonempty_contragredient_cuspidalProductIso)

universe uF uV uG

section Duality

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V P Q : Type uV} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
  {ρ : Representation ℂ G V} {π : Representation ℂ G P} {τ : Representation ℂ G Q}

private theorem kernel_le_of_dual_range_le
    (hcof : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K)
    (a : ρ.IntertwiningMap π) (b : ρ.IntertwiningMap τ) (hπ : IsSmooth π)
    (h : (contragredientMap a).toLinearMap.range ≤ (contragredientMap b).toLinearMap.range) :
    b.toLinearMap.ker ≤ a.toLinearMap.ker := by
  intro v hv
  apply eq_zero_of_smoothDual_annihilates π hπ
    (smoothBidual_injective_of_compact_cofinal hcof π hπ)
  intro ℓ
  have hmem := h (LinearMap.mem_range_self (contragredientMap a).toLinearMap ℓ)
  obtain ⟨m, hm⟩ := hmem
  have he := congrArg (fun f : SmoothDual ρ => f.val v) hm
  change m.val (b v) = ℓ.val (a v) at he
  change b v = 0 at hv
  change ℓ.val (a v) = 0
  simpa only [hv, map_zero] using he.symm

/-- An irreducible socle of the smooth dual gives the irreducible head of
an admissible representation. Smooth separation recovers the quotient kernel. -/
theorem head_of_dual_socle
    (hcof : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K)
    (hadm : ∀ (U : Type uV) [AddCommGroup U] [Module ℂ U] (σ : Representation ℂ G U),
      IsSmooth σ → Representation.IsIrreducible σ → IsAdmissible σ)
    (hρ : IsAdmissible ρ) (hπ : IsAdmissible π)
    (h : Langlands.Classification.IsIrreducibleSocle (smoothContragredient ρ) π) :
    Langlands.Classification.IsIrreducibleHead ρ (smoothContragredient π) := by
  have hd (U : Type uV) [AddCommGroup U] [Module ℂ U]
      (σ : Representation ℂ G U) (hs : IsAdmissible σ) (hi : Representation.IsIrreducible σ) :
      Representation.IsIrreducible (smoothContragredient σ) :=
    (isIrreducible_smoothContragredient_iff_of_bidual
      (by
        intro _ _ _ τ hτ
        exact smoothBidual_injective_of_compact_cofinal hcof τ hτ) σ hs.1
      ⟨smoothBidual_injective_of_compact_cofinal hcof σ hs.1,
        smoothBidual_surjective_of_compact_cofinal hcof σ hs⟩).mpr hi
  obtain ⟨hπi, j, hj, hunique⟩ := h
  let q := (contragredientMap j).comp (smoothBidual hρ.1)
  have hq : Function.Surjective q :=
    (contragredientMap_surjective_of_injective_of_compact_cofinal hcof hπ.1
      (isSmooth_smoothContragredient ρ) j hj).comp
      (smoothBidual_surjective_of_compact_cofinal hcof ρ hρ)
  refine ⟨hd P π hπ hπi, q, hq, ?_⟩
  intro U _ _ σ hi r hr
  have hs : IsSmooth σ := isSmooth_of_surjective r hr hρ.1
  have hdq := hunique _ (smoothContragredient (smoothContragredient π))
    (hd _ _ (isAdmissible_smoothContragredient_of_compact_cofinal hcof π hπ) (hd P π hπ hπi))
    (contragredientMap q) (contragredientMap_injective_of_surjective q hq)
  have hdr := hunique _ (smoothContragredient σ) (hd U σ (hadm U σ hs hi) hi)
    (contragredientMap r) (contragredientMap_injective_of_surjective r hr)
  have hrange := hdr.trans hdq.symm
  exact le_antisymm
    (kernel_le_of_dual_range_le hcof q r (isSmooth_smoothContragredient π) hrange.ge)
    (kernel_le_of_dual_range_le hcof r q hs hrange.le)

end Duality

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The unique irreducible quotient of each increasing-order segment product. -/
theorem segmentHeadExistence : SegmentHeadExistenceStatement.{uF, uV} F T := by
  let := T.topology
  intro Δ
  let := T.generalLinearTopologicalGroup Δ.degree
  obtain ⟨A, hA⟩ := Quotient.exists_rep Δ.base.cls
  have hrep : Δ.base.IsRepresentedBy A := hA
  let ρ (i : Fin Δ.length) := Δ.member i
  have hdegree : ∑ i, (ρ i).rank = Δ.degree := by simp [ρ, Segment.member, Nat.mul_comm]
  let B := T.cuspidalShape ρ hdegree
  let C := T.segmentFactor Δ A
  let D (i : Fin Δ.length) := dualRep T (C i)
  let I := T.cuspidalProductInduced ρ hdegree C
  have hclass (i : Fin Δ.length) :
      (⟨B.size i, B.positive i, (D i).isoClass⟩ :
        CuspidalDatum.{uV, uF} T) = dualDatum (ρ i) :=
    congrArg (CuspidalDatum.mk (B.size i) (B.positive i))
      (dualRep_represents (T.segmentFactor_isRepresentedBy Δ hrep i))
  have hinj : Function.Injective (fun i =>
      (⟨B.size i, B.positive i, (D i).isoClass⟩ :
        CuspidalDatum.{uV, uF} T)) := by
    intro i j hij
    have hdual : dualDatum (ρ i) = dualDatum (ρ j) := (hclass i).symm.trans (hij.trans (hclass j))
    apply Fin.ext
    apply segment_member_injective T Δ
    simpa only [dualDatum_dualDatum] using congrArg dualDatum hdual
  have hs := regularCuspidalProductSocle T Δ.degree Δ.degree_pos B D hinj
  change Langlands.Classification.HasIrreducibleSocle
    (T.cuspidalProductInduced (fun i => dualDatum (ρ i)) hdegree D).representation at hs
  obtain ⟨e⟩ := nonempty_contragredient_cuspidalProductIso ρ hdegree C
  obtain ⟨P, _, _, π, hπ⟩ := hs
  have hπ' := hπ.of_equiv (SmoothRep.equivOfIso e.symm)
  have hcof := Langlands.GeneralLinear.compactOpen_cofinal_allFieldBZ F T Δ.degree
  have hadm (U : Type (max uF uV)) [AddCommGroup U] [Module ℂ U]
      (σ : Representation ℂ (GeneralLinear Δ.degree F.Carrier) U)
      (hs : IsSmooth σ) (hi : Representation.IsIrreducible σ) : IsAdmissible σ :=
    (CuspidalSupport.cuspidalEmbedding F T Δ.degree (SmoothRep.of σ hs) hi).1
  have hπa : IsAdmissible π := by
    obtain ⟨j, hj, _⟩ := hπ'.2
    exact hadm P π (isSmooth_of_injective j hj I.contragredient.isSmooth) hπ'.1
  have hI : I.IsAdmissible :=
    Parabolic.normalizedInductionAdmissibility F T B _
      (FiniteTensor.external (fun i => (C i).obj.representation))
      (FiniteTensor.isAdmissible_external _ fun i => (C i).property.2.1)
  let S := SmoothRep.of (smoothContragredient π) (isSmooth_smoothContragredient π)
  exact ⟨S, A, hrep, head_of_dual_socle hcof hadm hI hπa hπ'⟩

end Langlands.AllFieldBZ.Classification
