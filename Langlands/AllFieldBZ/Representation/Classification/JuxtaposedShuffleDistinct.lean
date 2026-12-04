import Langlands.AllFieldBZ.Representation.Classification.JuxtaposedShuffleInducedIso
import Langlands.AllFieldBZ.Representation.CuspidalSupport.CuspidalTensorAssociationProof
import Langlands.Representation.Classification.JuxtaposedShuffleDistinct

/-! Distinct shuffle tensors on an integral juxtaposed cuspidal line. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.AllFieldBZ.Classification.JuxtaposedShuffle

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData
open Langlands.Classification (shuffleExponent)
open Langlands.Classification.JuxtaposedShuffle (eq_of_shuffleExponent_eq exists_natCast_shuffleExponent)
open Langlands.AllFieldBZ.Classification.SegmentFullJacquet (twistedFactor)
open Langlands.AllFieldBZ.CuspidalSupport (cuspidalDatum_eq_of_equiv)
open Langlands.CuspidalSupport (nontrivial_of_isIrreducible nonempty_equiv_of_factor_actions
  equivComp external_mulSingle_tprod)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- Equivalent natural twists `ν^a A` and `ν^b A` of a supercuspidal representation
have `a = b`. -/
theorem eq_of_segmentFactor_equiv {r : ℕ} (hr : 0 < r)
    (A : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := r)) (a b : ℕ)
    (E : letI := T.topology
      (twistedFactor T A (a : ℝ)).obj.representation.Equiv
        (twistedFactor T A (b : ℝ)).obj.representation) : a = b := by
  let := T.topology
  have h := cuspidalDatum_eq_of_equiv
    (ρ₁ := ⟨r, hr, (twistedFactor T A (a : ℝ)).isoClass⟩)
    (ρ₂ := ⟨r, hr, (twistedFactor T A (b : ℝ)).isoClass⟩)
    (twistedFactor T A (a : ℝ)) (twistedFactor T A (b : ℝ))
    rfl rfl (Equiv.refl _) (MonoidHom.id _) (fun _ _ _ => rfl) E
  change (⟨r, hr, A.isoClass⟩ : CuspidalDatum.{uV, uF} T).twist (a : ℝ) =
    (⟨r, hr, A.isoClass⟩ : CuspidalDatum.{uV, uF} T).twist (b : ℝ) at h
  apply Int.ofNat_inj.mp
  apply (⟨r, hr, A.isoClass⟩ : CuspidalDatum T).integralTwist_injective
    (cuspidalIntegralTwistFreeness T)
  simpa only [Int.cast_natCast] using h

/-- Two shuffle sets of size `q` with equivalent shuffle tensors are equal. -/
theorem eq_of_shuffleTensor_equiv {r : ℕ} (hr : 0 < r)
    (A : letI := T.topology; SupercuspidalRep.{uF, uV} (F := F.Carrier) (n := r))
    {q l : ℕ} {S S' : Finset (Fin (q + l))} (hS : S.card = q) (hS' : S'.card = q)
    (E : letI := T.topology
      (FiniteTensor.externalSmoothObject
        (shuffleFactors T A S l 0)).representation.Equiv
      (FiniteTensor.externalSmoothObject
        (shuffleFactors T A S' l 0)).representation) :
    S = S' := by
  let := T.topology
  refine eq_of_shuffleExponent_eq hS hS' fun k => ?_
  have hirr : ∀ s : ℝ, Representation.IsIrreducible (twistedFactor T A s).obj.representation :=
    fun s => (twistedFactor T A s).property.1
  have : ∀ s : ℝ, Nontrivial (twistedFactor T A s).obj := fun s =>
    nontrivial_of_isIrreducible (twistedFactor T A s).obj.representation (hρ := hirr s)
  have hE : Nonempty ((twistedFactor T A (shuffleExponent S l 0 k)).obj.representation.Equiv
      (twistedFactor T A (shuffleExponent S' l 0 k)).obj.representation) := by
    refine nonempty_equiv_of_factor_actions (i₀ := k) (j₀ := k)
      (V := fun i => (twistedFactor T A (shuffleExponent S l 0 i)).obj)
      (W := fun i => (twistedFactor T A (shuffleExponent S' l 0 i)).obj)
      (hρ := hirr _) (hσ := hirr _) ?_ ?_
      (equivComp E (MonoidHom.mulSingle _ k))
    · intro g v
      have hl := external_mulSingle_tprod
        (fun i => (shuffleFactors T A S l 0 i).representation) k g v
      exact hl
    · intro g w
      have hl := external_mulSingle_tprod
        (fun i => (shuffleFactors T A S' l 0 i).representation) k g w
      exact hl
  obtain ⟨E'⟩ := hE
  obtain ⟨a, ha⟩ := exists_natCast_shuffleExponent S l k
  obtain ⟨b, hb⟩ := exists_natCast_shuffleExponent S' l k
  rw [ha, hb] at E' ⊢
  rw [eq_of_segmentFactor_equiv T hr A a b E']

end Langlands.AllFieldBZ.Classification.JuxtaposedShuffle
