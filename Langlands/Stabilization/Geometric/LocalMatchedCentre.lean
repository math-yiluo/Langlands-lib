import Langlands.Stabilization.Geometric.LocalTransferCentre
import Langlands.Stabilization.Geometric.LocalAuxiliaryValuation
import Langlands.Stabilization.Geometric.LocalAuxiliaryCompact
import Langlands.Endoscopy.SimultaneousTransfer.NormalizerMatching
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalInterpolation
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum
import Langlands.GroupScheme.Reductive.RelativeCentralQuotientCenter

/-! # Nonvanishing on a matched row and smoothness of the auxiliary character -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.TransferCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Local Local.Weighted AuxiliaryHeight HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {M : SourceSpace F} {C : SourceCentre M}
  {e : LocalWeightedDatum M (WeilAt F)}

/-- The stable orbital evaluation after transfer at a point with a
specified rational match. -/
def matchedRow (x : e.pair.N.Pairs e.Y.E) : M.tests.Q →ₗ[ℂ] ℂ :=
  (e.Y.tests.eval x.val.1).comp e.transfer

set_option maxHeartbeats 600000 in
/-- Every scalar is attained on a matched row, even with the source test
supported in a prescribed open neighbourhood of the representatives. -/
theorem matchedRow_interpolate (x : e.pair.N.Pairs e.Y.E)
    (U : Set (rationalPoints M.G)) (ho : IsOpen U)
    (hu : ∀ i : ↥(e.pair.rows.coeff ⟨x.val.1, x.property.1⟩).support, i.val.val ∈ U) (v : ℂ) :
    ∃ f : SchwartzBruhat (rationalPoints M.G), Function.support f ⊆ U ∧
      matchedRow (e := e) x (M.tests.classOf f) = v := by
  classical
  let p : e.pair.N.rows e.Y.E := ⟨x.val.1, x.property.1⟩
  let a : Regular M.α →₀ ℂ := e.pair.rows.coeff p
  have h := e.pair.support_classes p
  obtain ⟨i₀, -⟩ := h.covers x.val.2 x.property
  let i : ↥a.support := i₀
  have hi : a i.val ≠ 0 := Finsupp.mem_support_iff.mp i.property
  let b (j : ↥a.support) : ℂ := if j = i then v / a i.val else 0
  obtain ⟨f, hf, hval⟩ := orbitalInterpolation M.D M.d a.support h.separates
    (fun j => semisimpleOrbitProper _ M.D.reductive _ M.D.finiteOrder _
      (M.D.model j.val).toSemisimpleModel (M.D.le j.val))
    (fun j => e.pair.A.centralizer_le_ker (h.mem j))
    (fun j => M.D.discriminant_ne_zero j.val) U ho hu b
  refine ⟨f, hf, ?_⟩
  change e.Y.tests.eval p.val (e.transfer (M.tests.classOf f)) = v
  rw [e.matchesTests f p]
  change Finsupp.linearCombination ℂ (M.D.normalized M.d) a f = v
  erw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, ← Finset.sum_coe_sort]
  change ∑ j : ↥a.support, (a j.val • M.D.normalized M.d j.val) f = v
  simp only [LinearMap.smul_apply, smul_eq_mul, hval, b, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact mul_div_cancel₀ _ hi

variable (B : TransferCentre e C)

include B in
theorem transfer_ne_zero : e.transfer ≠ 0 := by
  obtain ⟨f, -, hf⟩ := matchedRow_interpolate B.base univ isOpen_univ (fun _ => mem_univ _) 1
  intro h
  rw [matchedRow, LinearMap.comp_apply, h, LinearMap.zero_apply, map_zero] at hf
  exact zero_ne_one hf

theorem smooth_full : IsLocallyConstant B.full.ζ :=
  B.smooth B.transfer_ne_zero

theorem central_downstairs : B.Z ≤ centralPoints e.Y.H := by
  intro x hx
  obtain ⟨y, rfl⟩ := e.Y.E.project_surjective x
  let : Flat e.Y.E.π.hom.hom.left := e.Y.E.quotient.1
  let : Surjective e.Y.E.π.hom.hom.left := e.Y.E.quotient.2.1
  exact center_le_comap_of_flat_surjective_hom e.Y.E.π _ (B.central (show y ∈ B.lifts from hx))

theorem compact_full (hc : IsClosed (B.Z : Set (rationalPoints e.Y.H))) :
    B.full.CompactFibres (fullValuation e.Y) :=
  compact_valuation_fibre e.Y hc B.central

end Langlands.Stabilization.Geometric.TransferCentre
