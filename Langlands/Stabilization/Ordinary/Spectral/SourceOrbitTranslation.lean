import Langlands.Stabilization.Ordinary.Spectral.SourceOrbitForms
import Langlands.GroupScheme.Rational.RationalCenterComparisonProof

/-! # Central pullback of ordinary source tests and their orbital forms -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.GeometricTransfer Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm
open Langlands.Stabilization.Local Langlands.Stabilization.Local.Weighted
open Langlands.Stabilization.Geometric
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Langlands.Stabilization.Local.Weighted.twistedPointTotallyDisconnected

namespace Langlands.Stabilization.Ordinary.Spectral

open TestRestrictions CentralTranslation
open HeightChart Langlands.TraceFormula.Ordinary Langlands.HarishChandraSchwartz
open scoped Pointwise

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)

private theorem pull_support (k : centralPoints X.G) (f : C.compactTests) :
    HasCompactSupportModulo C.Z (fun x => f.val.val (k.val * x)) := by
  obtain ⟨S, hS, hs⟩ := (mem_centralCompact.mp f.property).2
  refine ⟨(fun x => k.val⁻¹ * x) '' S, hS.image (continuous_const.mul continuous_id), ?_⟩
  have hsub : tsupport (fun x => f.val.val (k.val * x)) ⊆
      (fun x => k.val * x) ⁻¹' tsupport f.val.val :=
    closure_minimal (fun x hx => subset_tsupport _ hx)
      ((isClosed_tsupport _).preimage (continuous_const.mul continuous_id))
  intro x hx
  obtain ⟨z, hz, y, hy, he⟩ := hs (hsub hx)
  refine ⟨z, hz, k.val⁻¹ * y, ⟨y, hy, rfl⟩, ?_⟩
  have hc := SimultaneousTransfer.commute_of_mem_center k.property z
  change z * y = k.val * x at he
  change z * (k.val⁻¹ * y) = x
  rw [hc.inv_left.symm.left_comm, he, inv_mul_cancel_left]

private theorem pull_ac (k : centralPoints X.G) (f : C.compactTests) :
    (fun x => f.val.val (k.val * x)) ∈ (twistedHeight X.α).ac := by
  obtain ⟨K, hK⟩ := f.val.property.1
  refine mem_ac_of_hasCompactSupportModulo _ C.compact ⟨K, ?_⟩ (pull_support C k f)
  intro a ha b hb x
  change f.val.val (k.val * (a * x * b)) = f.val.val (k.val * x)
  rw [← mul_assoc, (SimultaneousTransfer.commute_of_mem_center k.property a).left_comm]
  exact hK a ha b hb _

/-- The central action by pullback on tests with prescribed central character. -/
def sourcePull (k : centralPoints X.G) : Module.End ℂ C.compactTests where
  toFun f := ⟨⟨_, pull_ac C k f⟩, mem_centralCompact.mpr ⟨by
    intro z x
    change f.val.val (k.val * (z.val * x)) = (C.ζ z : ℂ)⁻¹ * f.val.val (k.val * x)
    rw [(SimultaneousTransfer.commute_of_mem_center k.property z.val).left_comm]
    exact (mem_centralCompact.mp f.property).1 z _, pull_support C k f⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sourcePull_apply (k : centralPoints X.G) (f : C.compactTests) (x : rationalPoints X.G) :
    (sourcePull C k f).val.val x = f.val.val (k.val * x) := rfl

variable (meas : ∀ z : centralPoints X.G, Measures X z)
  {J : Type} (b : Module.Basis J ℂ (sourceOver X {1}))

theorem sourcePull_slice (k : centralPoints X.G) (p : rationalPoints X.G) (f : C.compactTests) :
    invariantMap (meas k) (C.sliceClass ((twistedHeight X.α).height (k.val * p)) f) =
      C.sliceClass ((twistedHeight X.α).height p) (sourcePull C k f) := by
  let D := twistedHeight X.α
  have he : CentralTranslation.source X k (D.slice (D.height (k.val * p)) f.val) =
      D.slice (D.height p) (sourcePull C k f).val := by
    apply Subtype.ext
    funext x
    change point (D.height (k.val * p)) (D.height (k.val * x)) * f.val.val (k.val * x) =
      point (D.height p) (D.height x) * f.val.val (k.val * x)
    by_cases h : D.height x = D.height p <;> simp [height_mul_left, point, h]
  exact congrArg X.tests.classOf he

theorem sourceOrbitForm_pull (k z : centralPoints X.G) (j : J) (f : C.compactTests) :
    sourceOrbitForm C meas b (k * z) j f = sourceOrbitForm C meas b z j (sourcePull C k f) := by
  rw [sourceOrbitForm_apply, ← TranslatedUnipotent.pull_mul, sourceOrbitForm_apply]
  exact congrArg ((b j).val ∘ invariantMap (meas z)) (sourcePull_slice C meas k z.val f)

/-- Valuation height on the full central group. -/
abbrev sourceCentralChart (X : SourceSpace F) :=
  subgroupHeight (ordinaryChart X.D.reductive) (centralPoints X.G)

theorem sourceCentralChart_compact (X : SourceSpace F) :
    IsCompact ((sourceCentralChart X).kernel : Set (centralPoints X.G)) := by
  have he : centralPoints X.G = Subgroup.center (rationalPoints X.G) :=
    rationalCenterComparison F X.G X.D.reductive
  refine compact_central_valuation_kernel X.D.reductive ?_ he.le
  rw [he]
  have hm : (Subgroup.center (rationalPoints X.G) : Set (rationalPoints X.G)) =
      ⋂ y, {x | y * x = x * y} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_center_iff]
  rw [hm]
  exact isClosed_iInter fun y => isClosed_eq (continuous_const.mul continuous_id)
    (continuous_id.mul continuous_const)

/-- The prescribed period subgroup viewed inside the full central group. -/
abbrev sourcePeriodGroup := C.Z.comap (centralPoints X.G).subtype

/-- Central valuation class of an arbitrary point of the ambient group. -/
def sourceHeightClass (x : rationalPoints X.G) :
    valuationLattice X.G ⧸ centralPeriods (sourceCentralChart X) (sourcePeriodGroup C) :=
  QuotientAddGroup.mk' _ ((ordinaryChart X.D.reductive).height x)

theorem sourceOrbitForm_support (hα : X.α = Iso.refl X.G)
    (q : valuationLattice X.G ⧸ centralPeriods (sourceCentralChart X) (sourcePeriodGroup C))
    (f : C.compactTests) (hf : ∀ x, sourceHeightClass C x ≠ q → f.val.val x = 0)
    (z : centralPoints X.G) (hz : sourceHeightClass C z.val ≠ q) (j : J) :
    sourceOrbitForm C meas b z j f = 0 := by
  let D := twistedHeight X.α
  have hs : D.slice (D.height z.val) f.val = 0 := by
    apply Subtype.ext
    funext x
    change point (D.height z.val) (D.height x) * f.val.val x = 0
    by_cases h : D.height x = D.height z.val
    · have hc : sourceHeightClass C x = sourceHeightClass C z.val := by
        unfold sourceHeightClass
        rw [← ordinaryLogEquiv_height _ hα x, ← ordinaryLogEquiv_height _ hα z.val]
        exact congrArg (fun y => QuotientAddGroup.mk' _ (ordinaryLogEquiv X.D.reductive hα y)) h
      rw [hf _ (hc ▸ hz), mul_zero]
    · simp [point, h]
  have he : C.sliceClass (D.height z.val) f = 0 :=
    (congrArg X.tests.classOf hs).trans (map_zero X.tests.classOf)
  rw [sourceOrbitForm_apply, he, map_zero, map_zero]

end Langlands.Stabilization.Ordinary.Spectral
