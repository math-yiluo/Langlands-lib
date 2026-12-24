import Langlands.Endoscopy.Classification.InductionCoordinates
import Langlands.Endoscopy.ECR.ParabolicDescent
import Langlands.HarmonicAnalysis.SchwartzBruhatProduct

/-! # Residual slices of a normalized constant term -/

noncomputable section
namespace Langlands.Endoscopy.Classification.ParabolicModel.Coordinates
open MeasureTheory HarmonicAnalysis ECR.Parabolic
universe g u v w l

variable {L H : LocalGroup.{g}} {X : Type g} [Group X] [TopologicalSpace X]
    [MeasurableSpace X] [NonarchimedeanGroup L.X]
    {P : ParabolicModel L.X (X × H.X)} {dy : Measure (X × H.X)} (C : P.Coordinates dy)

/-- The component of a Levi element is the component of the residual coordinate.
The radical acts in the identity component. -/
structure Components : Prop where
  normal : L.identity.toSubgroup.Normal
  radical : C.U ≤ L.identity.toSubgroup
  levi : ∀ m : C.M, m.val ∈ L.identity ↔ (C.e m).2 ∈ H.identity

omit [NonarchimedeanGroup L.X] in
private theorem conjugate_iff (hn : L.identity.toSubgroup.Normal) (k a : L.X) :
    k⁻¹ * a * k ∈ L.identity ↔ a ∈ L.identity := by
  change k⁻¹ * a * k ∈ L.identity.toSubgroup ↔ a ∈ L.identity.toSubgroup
  rw [hn.mem_comm_iff, ← mul_assoc, mul_inv_cancel, one_mul]

variable [SecondCountableTopology L.X]

/-- The component law holds pointwise before integration in both variables. -/
theorem Components.zero (hc : C.Components) (f : SchwartzBruhat L.X) (y : X × H.X)
    (hz : ∀ a, (a ∈ L.identity ↔ y.2 ∈ H.identity) → f a = 0) :
    C.constant f y = 0 := by
  rw [constant_apply]
  let m := C.e.symm y
  have h (z : C.chart.U × C.chart.K) :
      f (z.2.val⁻¹ * (C.chart.j m * z.1.val) * z.2.val) = 0 := by
    apply hz
    rw [conjugate_iff hc.normal, C.embedding]
    have hu : z.1.val ∈ L.identity.toSubgroup := hc.radical (C.radical ▸ z.1.property)
    refine (L.identity.toSubgroup.mul_mem_cancel_right hu).trans ((hc.levi m).trans ?_)
    rw [show C.e m = y from C.e.apply_symm_apply y]
  unfold SimultaneousTransfer.ParabolicChart.constant
  apply mul_eq_zero_of_right
  apply integral_eq_zero_of_ae
  filter_upwards with z
  exact mul_eq_zero_of_right _ (h z)

variable [T2Space X] {D : ECR.Catalog.{u,v,w}} {b : Multiset D.Block}
  {A : GeneralLinearData.{u,v,w,l} D b} (e : A.Test ≃ SchwartzBruhat X)

private def samples (f : SchwartzBruhat L.X) :=
  finiteSchwartzExpansion (fun x : X => fun z : H.X => C.constant f (x,z))
    (C.constant f).isLocallyConstant_curry (C.constant f).hasCompactSupport_curry

/-- The residual tests are evaluations at actual GL sample points. -/
def slices (f : SchwartzBruhat L.X) : Expansion A (SchwartzBruhat H.X) where
  n := (C.samples f).size
  gl j := e.symm ((C.samples f).functions j)
  rest j := (C.constant f).sliceSnd ((C.samples f).samples j)

theorem slices_expand (f : SchwartzBruhat L.X) (y : X × H.X) :
    C.constant f y = ∑ j, e ((C.slices e f).gl j) y.1 * (C.slices e f).rest j y.2 := by
  unfold slices
  simp only [Equiv.apply_symm_apply, SchwartzBruhat.sliceSnd_apply]
  exact (C.samples f).expansion y.2 y.1

theorem slices_component (hc : C.Components) (f : SchwartzBruhat L.X)
    (j : Fin (C.slices e f).n) (z : H.X)
    (hz : ∀ a, (a ∈ L.identity ↔ z ∈ H.identity) → f a = 0) :
    (C.slices e f).rest j z = 0 :=
  Components.zero C hc f ((C.samples f).samples j,z) hz

/-- Fix the residual variable to obtain a GL test. -/
def glSlice (f : SchwartzBruhat L.X) (z : H.X) : SchwartzBruhat X :=
  (C.constant f).compLeftInverse (fun x => (x,z)) Prod.fst
    (continuous_id.prodMk continuous_const) continuous_fst (fun _ => rfl)

/-- Contraction is independent of the sampled expansion and has the sheet
normalization of `Expansion.average`. -/
theorem slices_average (D : Distribution X) (he : ∀ u, D (e u) = A.theta u)
    (f : SchwartzBruhat L.X) (d : ℕ) (z : H.X) :
    (C.slices e f).average A d A.theta Subtype.val z = (d : ℂ)⁻¹ * D (C.glSlice f z) := by
  have eq : C.glSlice f z = ∑ j, (C.slices e f).rest j z • e ((C.slices e f).gl j) := by
    ext x
    simp only [glSlice, SchwartzBruhat.compLeftInverse_apply, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
    exact (C.slices_expand e f (x,z)).trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  unfold Expansion.average
  rw [eq, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, he, smul_eq_mul, mul_comm]

end Langlands.Endoscopy.Classification.ParabolicModel.Coordinates
