import Langlands.Global.GeneralLinearResidualDatumImageSection
import Langlands.Global.GeneralLinearResidualDatumSwapSign
import Langlands.Global.GeneralLinearResidualDatumCommonClass

/-! # The adjacent sign at the zero parameter suffices for ordered exponents -/
noncomputable section
open NumberField Filter CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearResidual
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.GroupSchemeFunctions
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open DatumGramContour
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (a : ℕ) {b : ℕ} (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
local notation "N" => (a + 1)
local notation "Ad" => AdelicGroupPoints F (groupScheme (Fin N) (CommRingCat.of F))

/-- At the zero spectral parameter, a specified block swap negates
every section of the given shape with one common split-trivial
cuspidal class. -/
def HasOriginSign (i j : Fin b) : Prop :=
  ∀ (T : ∀ k, CuspidalOperatorRealization F (d k)), (∀ k, IsTrivialOnSplitCentre (T k)) →
    HasCommonDatumClass F T → ∀ v : Ad → ℂ,
    IsCuspidalDatumSection d hd T (v ∘ (adelicHomeomorph F N).symm) →
    HasSlotExpansion F a d hd (Equiv.swap i j) v 0 (-v)

variable {F a d hd} {i j : Fin b}
    {S : ∀ k, CuspidalOperatorRealization F (d k)} {φ : AdelicGL F (a + 1) → ℂ}

private theorem HasOriginSign.of_same_shape (H : HasOriginSign F a d hd i j)
    {d' : Fin b → ℕ} {hd' : ∑ k, (d' k + 1) = a + 1} (he : d' = d)
    (T : ∀ k, CuspidalOperatorRealization F (d' k)) (hT : ∀ k, IsTrivialOnSplitCentre (T k))
    (hcommon : HasCommonDatumClass F T) (v : Ad → ℂ)
    (hv : IsCuspidalDatumSection d' hd' T (v ∘ (adelicHomeomorph F N).symm)) :
    HasSlotExpansion F a d hd (Equiv.swap i j) v 0 (-v) := by
  subst d'
  exact H T hT hcommon v hv

theorem HasOriginSign.swapSign (H : HasOriginSign F a d hd i j) (hij : i.val + 1 = j.val)
    (hS : ∀ k, IsTrivialOnSplitCentre (S k)) (hφ : IsCuspidalDatumSection d hd S φ)
    (hcommon : HasCommonDatumClass F S) (C : DatumGramContour F a d hd) (hc : C.HasCorootChart) :
    C.HasSwapSign hc φ i j := by
  let hs := (isConnectedReductive_generalLinear F (Fin N)).smoothDimension_spec
  let hcalc := adelicDifferentialCommutator_of_smooth F (groupScheme (Fin N) (CommRingCat.of F)) hs
  have hv : φ ∘ adelicHomeomorph F N ∈ datumSquareForms F a d hd :=
    hφ.isSquareIntegrableInducedForm_family (Nat.succ_pos a) hS hs hcalc
  intro w hw
  refine Eventually.of_forall fun z hz he => ?_
  obtain ⟨u,hu⟩ := C.exists_slotImage hc hw hv hz
  refine ⟨u,hu,(C.isSlotImage_iff hc).mpr ?_⟩
  have hd' : (fun k => d (w.symm k)) = d := by
    funext k
    simpa using ((C.mem_weylSlots_iff hc w).mp hw (w.symm k)).symm
  have ht := ((C.isSlotImage_iff hc).mp hu).permutedSection hS hφ
  have hu₀ := H.of_same_shape hd' (fun k => S (w.symm k)) (fun k => hS (w.symm k))
    (fun k l => hcommon (w.symm k) (w.symm l)) u ht
  exact hu₀.adjacent hij (fun k => hz (w.symm k)) (by simp only [Function.comp_apply,he,sub_self,Pi.zero_apply])

/-- No sign hypotheses at nonzero spectral parameters are needed. -/
theorem HasDatumPacketEvaluation.speh_of_origin_sign {s : Fin b → ℂ}
    (H : HasDatumPacketEvaluation d hd S φ s) (hr : Antitone (fun k => (s k).re))
    (hij : i.val + 1 = j.val) (h : HasOriginSign F a d hd i j) :
    HasResidualSpehShape F d (datumNormTwists F S s) := by
  have hcommon := H.common
  apply H.speh_of_swap_sign hr (show i ≠ j by omega)
  obtain ⟨hS,hφ,_⟩ := H
  exact h.swapSign hij hS hφ hcommon

end Langlands.Global.GeneralLinearResidual
