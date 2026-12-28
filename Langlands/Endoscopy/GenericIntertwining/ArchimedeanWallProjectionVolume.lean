import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallSlope
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanProjection
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallQuotients
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootCoarsening

/-! # The root volume under refinement of a wall integral -/

noncomputable section
set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.RealReductive Module MeasureTheory
open scoped NNReal

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S T : ParabolicPair R} {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {w : WeylLift P Q} {W : WeylLift (P.refinement A) (Q.refinement B)}

theorem inverse_inner (hi : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸)) :
    R.ad w.inverseLift.rep⁻¹ (A.regularElement : 𝔸) = (B.regularElement : 𝔸) := by
  change R.ad (w.rep⁻¹)⁻¹ _ = _
  rw [← hi, inv_inv, ← R.ad_mul, mul_inv_cancel, R.ad_one]

private theorem projection_exp_eq (hr : W.rep = w.rep) (X : w.reverseSpace) (Y : W.reverseSpace)
    (hXY : (X : 𝔸) = (Y : 𝔸)) :
    (projection hr).push (w.expDomain X) = W.expDomain Y := by
  obtain ⟨n, hn, he⟩ := (projection hr).push_mk (w.reverseExpHomeomorph X).val
  refine he.trans ?_
  apply congrArg (Quotient.mk _ : radical (Q.refinement B) → W.domain)
  apply Subtype.ext
  apply R.isEmbedding.injective
  change R.toUnits (n : G) = R.toUnits ((W.reverseExpHomeomorph Y).val : G)
  rw [hn, w.toUnits_reverseExpHomeomorph, W.toUnits_reverseExpHomeomorph, hXY]

/-- Keeping the inner chamber fixed introduces no new integration directions. -/
theorem reverseSpace_refinement (hr : W.rep = w.rep)
    (hi : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸)) :
    w.reverseSpace = W.reverseSpace := by
  have hle : W.reverseSpace ≤ w.reverseSpace := by
    rw [W.reverseSpace_eq_biSup]
    refine iSup₂_le fun β hβ X hX => ?_
    have hr' : W.inverseLift.rep = w.inverseLift.rep := congrArg Inv.inv hr
    apply w.rootSpace_le_reverse (refinement_inversion hr' (inverse_inner hi) hβ)
    obtain ⟨hX, h⟩ := (Q.refinement B).mem_rootSpace.mp hX
    refine Q.mem_rootSpace.mpr ⟨hX, fun Y => ?_⟩
    change _ = β (Q.refinementSplitEquiv B (0, Y)) • X
    simpa only [Q.coe_refinementSplitEquiv, Submodule.coe_zero, zero_add] using
      h (Q.refinementSplitEquiv B (0, Y))
  refine le_antisymm ?_ hle
  intro X hX
  obtain ⟨Y, hY⟩ := W.expDomain.surjective ((projection hr).push (w.expDomain ⟨X,hX⟩))
  have he := w.expDomain.injective (projection_injective hr
    ((projection_exp_eq hr ⟨Y, hle Y.property⟩ Y rfl).trans hY))
  exact (show (Y : 𝔸) = X from congrArg Subtype.val he) ▸ Y.property

/-- In exponential coordinates the projection is the identity on ambient vectors. -/
def projectionLinear (hr : W.rep = w.rep)
    (hi : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸)) :
    w.reverseSpace ≃L[ℝ] W.reverseSpace :=
  (LinearEquiv.ofEq _ _ (reverseSpace_refinement hr hi)).toContinuousLinearEquiv

theorem projection_exp (hr : W.rep = w.rep)
    (hi : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸)) (X : w.reverseSpace) :
    (projection hr).push (w.expDomain X) = W.expDomain (projectionLinear hr hi X) :=
  projection_exp_eq hr X _ rfl

variable [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace W.domain] [BorelSpace W.domain]

set_option maxHeartbeats 800000 in
theorem projection_preserving (hr : W.rep = w.rep)
    (hi : R.ad w.rep⁻¹ (B.regularElement : 𝔸) = (A.regularElement : 𝔸))
    (M : RootBases T) (h : S.splitPart ≤ T.splitPart) (r : ℝ≥0)
    (b : WeylLift S Q) (c : WeylLift T (Q.refinement B)) (hc : c.rep = b.rep) :
    MeasurePreserving (projection hr).push ((M.coarsen h).rootVolume r b w) (M.rootVolume r c W) := by
  let : MeasurableSpace w.reverseSpace := borel _
  let : BorelSpace w.reverseSpace := ⟨rfl⟩
  let : MeasurableSpace W.reverseSpace := borel _
  let : BorelSpace W.reverseSpace := ⟨rfl⟩
  let l := projectionLinear hr hi
  have hm := (continuous_projection hr).measurable
  have hl := l.continuous.measurable
  have he : (projection hr).push ∘ w.expDomain = W.expDomain ∘ l := funext (projection_exp hr hi)
  have hv : (((M.coarsen h).inversionBasis b w).map l.toLinearEquiv).addHaar =
      (M.inversionBasis c W).addHaar := by
    apply RootBases.addHaar_eq_of_subset
    intro i
    obtain ⟨j, hj⟩ := (M.mem_coarsen_inversionBasis h b w _).mp (Set.mem_range_self i)
    rw [Basis.map_apply, M.mem_inversionBasis]
    refine ⟨j, ?_⟩
    rw [hc, hj]
    rfl
  refine ⟨hm, ?_⟩
  rw [RootBases.rootVolume, RootBases.rootVolume, Measure.map_map hm w.expDomain.measurable,
    he, ← Measure.map_map W.expDomain.measurable hl, Measure.map_smul _ hl.aemeasurable,
    Basis.map_addHaar, hv, l.toLinearEquiv.finrank_eq]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
