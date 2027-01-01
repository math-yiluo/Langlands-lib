import Langlands.Endoscopy.Real.ProductRealRotationTraceSquareRows
import Langlands.Endoscopy.Real.ProductRealRotationTraceLocalTests
import Langlands.Endoscopy.Real.ProductRealRotationTraceIndependence

/-! # Interpolation of regular Weyl integrals by a single smooth test -/
noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
open RealReductive RealReductive.RealReductiveGroup MeasureTheory
open scoped RealReductive
open EllipticPlanes EllipticCohomology TorusCocycle
open private interpolate from Langlands.Endoscopy.Real.ProductRealRotationTraceIndependence

universe u v r
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} {s : Shape} {F : Frame R 𝔥 P s}
  {S : Set R.zeroGroup} {ι : Type r} [Fintype ι]

/-- Smooth tests with compact support in the given set, as a complex vector space. -/
def sliceTestSpace (S : Set R.zeroGroup) : Submodule ℂ (TestFunction R 1) where
  carrier := sliceTests S
  zero_mem' := by
    change tsupport (fun _ : R.zeroGroup => (0 : ℂ)) ⊆ S
    simp [tsupport]
  add_mem' {f g} hf hg :=
    (tsupport_add (fun x : R.zeroGroup => f.val x) (fun x => g.val x)).trans (Set.union_subset hf hg)
  smul_mem' a f hf :=
    (tsupport_smul_subset_right (fun _ => a) (fun x : R.zeroGroup => f.val x)).trans hf

variable (μ : Measure R.zeroGroup) [IsLocallyFiniteMeasure μ] {b : R.zeroGroup → ℂ}

/-- Integration against a scalar continuous on the given set. -/
def sliceFunctional (hb : ContinuousOn b S) : sliceTestSpace S →ₗ[ℂ] ℂ where
  toFun f := slicePairing μ b f.val
  map_add' f g := by
    change (∫ x : R.zeroGroup, (f.val.val x + g.val.val x) * b x ∂μ) = _
    simp_rw [add_mul]
    exact integral_add (integrable_sliceTest hb f.property) (integrable_sliceTest hb g.property)
  map_smul' a f := by
    change (∫ x : R.zeroGroup, a * f.val.val x * b x ∂μ) = a * slicePairing μ b f.val
    simp_rw [mul_assoc,integral_const_mul]
    rfl

private theorem slicePairing_sum (c : ι → R.zeroGroup → ℂ) (hc : ∀ i, ContinuousOn (c i) S)
    (a : ι → ℂ) {f : TestFunction R 1} (hf : f ∈ sliceTests S) :
    slicePairing μ (fun x => ∑ i, a i * c i x) f = ∑ i, a i * slicePairing μ (c i) f := by
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      Integrable (fun x : R.zeroGroup => a i * (f.val x * c i x)) μ :=
    (integrable_sliceTest (hc i) hf).const_mul _
  unfold slicePairing
  simp_rw [Finset.mul_sum, mul_left_comm (f.val _) (a _) _]
  rw [integral_finsetSum _ hi]
  simp_rw [integral_const_mul]

variable [μ.IsOpenPosMeasure] (hR : R.IsInnerType) (hS : IsOpen S)
  (c : ι → R.zeroGroup → ℂ) (hc : ∀ i, ContinuousOn (c i) S)
  (hl : LinearIndependent ℂ (fun i (x : S) => c i x.val))

include hR hS hl in
theorem linearIndependent_sliceFunctional :
    LinearIndependent ℂ (fun i => sliceFunctional μ (hc i)) := by
  refine Fintype.linearIndependent_iff.mpr fun a ha => ?_
  let B (x : R.zeroGroup) := ∑ i, a i * c i x
  have hB : ContinuousOn B S := continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hc i)
  have he : (0 : R.zeroGroup → ℂ) =ᵐ[μ.restrict S] B := by
    refine ae_eq_of_sliceTests hR hS hB continuous_const.locallyIntegrable fun f hf => ?_
    have h := DFunLike.congr_fun ha (⟨f,hf⟩ : sliceTestSpace S)
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,LinearMap.zero_apply] at h
    rw [show slicePairing μ 0 f = 0 by simp [slicePairing],slicePairing_sum μ c hc a hf]
    exact h.symm
  have hz := Measure.eqOn_open_of_ae_eq he hS continuousOn_const hB
  refine Fintype.linearIndependent_iff.mp hl a ?_
  funext x
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  exact (hz x.property).symm

include hR hS hc hl in
theorem sliceTests_interpolate (a : ι → ℂ) :
    ∃ f ∈ sliceTests S, ∀ i, slicePairing μ (c i) f = a i := by
  have hi := linearIndependent_sliceFunctional μ hR hS c hc hl
  obtain ⟨f,hf⟩ := interpolate (V := ↥(sliceTestSpace S)) (T := fun i => sliceFunctional μ (hc i)) hi a
  exact ⟨f.val,f.property,fun i => congrFun hf i⟩

namespace RotationModel
variable {hc' : R.IsConnectedRealPoints} {ht : R.IsCompactCartan 𝔥}
  {m : ℕ} {z : PairSigns m} {k : Fin m → ℕ} {hn : s.NO = 2 * (m + 1)}
  {d : ℝˣ} {e : Chart d z} (M : F.RotationModel hc' ht hn e) (E : ComplexChart e)
  (hm : Continuous M.iso) (hm' : Continuous M.iso.symm)
  (hind : LinearIndependent ℝ F.form) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (hP : R.IsCartanPositiveSystem 𝔥 P)

include hind hP in
theorem regularSlice_interpolate (ha : StrictAnti k) (hp : ∀ i, 0 < k i)
    (a : RotationSigns z → ℂ) : ∃ f ∈ sliceTests (M.squareLocus E hm hm'),
      ∀ y, slicePairing μ (M.regularSlice E hm hm' (stableWeight k - torusRho m) y.val) f = a y := by
  refine sliceTests_interpolate μ (connectedRealPointsInnerType A G R hc')
    (M.isOpen_squareLocus E hm hm' hind hP) _ ?_ (M.linearIndependent_squareEntry E hm hm' ha hp) a
  intro y
  exact (M.continuousOn_regularSlice E hm hm' hind hP
    (show (stableWeight k - torusRho m) none = 0 from rfl) y.val).mono (M.squareLocus_subset E hm hm')

end RotationModel
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan.Frame
