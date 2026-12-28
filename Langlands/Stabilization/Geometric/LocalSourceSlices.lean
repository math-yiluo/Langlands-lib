import Langlands.Stabilization.Geometric.LocalSourceCentre
import Langlands.Stabilization.Geometric.LocalTestDomain

/-! # Translated unipotent and stable restrictions on central character tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Stabilization.Geometric.SourceCentre

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted Endoscopy.Weighted.OrbitalGerm
open Local Local.HeightChart Local.Weighted SourceHeight Ordinary.TestRestrictions
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] twistedPointTotallyDisconnected

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} (C : SourceCentre X)
  {Z J : Type} (T : TranslatedUnipotent X Z J)

/-- Compact orbital class at one rational height of the ambient group. -/
def sliceClass (y : HeightImage X.α) : C.compactTests →ₗ[ℂ] X.tests.Q :=
  (sourceComponent X y).comp (C.values.comp C.includeCompact)

/-- Parabolic translated unipotent restrictions on every slice. -/
def zeroTests : Submodule ℂ C.compactTests :=
  ⨅ y : HeightImage X.α, T.zeroSpace (H := C.compactTests) (C.sliceClass y)

/-- All translated unipotent restrictions on every slice. -/
def doubleZeroTests : Submodule ℂ C.compactTests :=
  ⨅ y : HeightImage X.α, T.doubleZeroSpace (H := C.compactTests) (C.sliceClass y)

/-- Parabolic restrictions and vanishing of stable orbital integrals. -/
def unsZeroTests (R : StableSource X) : Submodule ℂ C.compactTests :=
  ⨅ y : HeightImage X.α, T.unsZeroSpace (H := C.compactTests) (C.sliceClass y) R

theorem doubleZeroTests_le : C.doubleZeroTests T ≤ C.zeroTests T := by
  intro f hf
  rw [doubleZeroTests, Submodule.mem_iInf] at hf
  rw [zeroTests, Submodule.mem_iInf]
  intro y
  refine (T.mem_zeroSpace _).mpr fun z j _ => ?_
  exact mem_localDoubleZero.mp (hf y) z j

theorem unsZeroTests_le (R : StableSource X) : C.unsZeroTests T R ≤ C.zeroTests T :=
  iInf_mono fun _ => inf_le_left

theorem slice_stable (H : SourceHeight X) (R : StableSource X) (f : C.compactTests) :
    (∀ y, C.sliceClass y f ∈ stableKernel X.tests (sourceRows X R)) ↔
      ∀ i, (H.stable R).eval i (C.values (C.includeCompact f)) = 0 := by
  constructor
  · intro h i
    exact (Submodule.mem_iInf _).mp (h (H.height (H.parameter.index i))) i
  · intro h y
    refine (Submodule.mem_iInf _).mpr fun i => ?_
    change (H.stable R).row i
      (sourceComponent X y (C.values (C.includeCompact f))) = 0
    rw [Evaluations.eval_component, h, mul_zero]

theorem mem_unsZeroTests (H : SourceHeight X) (R : StableSource X) (f : C.compactTests) :
    f ∈ C.unsZeroTests T R ↔ f ∈ C.zeroTests T ∧
      ∀ i, (H.stable R).eval i (C.values (C.includeCompact f)) = 0 := by
  rw [← C.slice_stable H R, unsZeroTests, zeroTests, Submodule.mem_iInf, Submodule.mem_iInf]
  exact ⟨fun h => ⟨fun y => (h y).1, fun y => (h y).2⟩, fun h y => ⟨h.1 y, h.2 y⟩⟩

variable (H : SourceHeight X) (c : Z → H.Occupied) (ht : ∀ z, T.centre z = H.centre (c z))

include ht

/-- Evaluation on a translated basis vector picks out just its own height. -/
theorem slice_basis (f : C.compactTests) (z : Z) (j : J) (y : HeightImage X.α) :
    (T.basis z j).val (C.sliceClass y f) = point y (H.height (c z).val) *
      (T.basis z j).val (C.sliceClass (H.height (c z).val) f) := by
  have hd : (T.basis z j).val ∈ (H.centre (c z)).distributions := by
    rw [← ht]
    exact (T.basis z j).property
  rw [GermCentre.distributions_eq, regularNear_singleton] at hd
  exact H.slice (c z).val (C.values (C.includeCompact f)) hd y

theorem mem_zeroTests (f : C.compactTests) :
    f ∈ C.zeroTests T ↔ ∀ z j, j ∈ T.par →
      (T.basis z j).val (C.sliceClass (H.height (c z).val) f) = 0 := by
  rw [zeroTests, Submodule.mem_iInf]
  constructor
  · exact fun h z j hj => (T.mem_zeroSpace _).mp (h (H.height (c z).val)) z j hj
  · intro h y
    refine (T.mem_zeroSpace _).mpr fun z j hj => ?_
    rw [C.slice_basis T H c ht, h z j hj, mul_zero]

theorem mem_doubleZeroTests (f : C.compactTests) :
    f ∈ C.doubleZeroTests T ↔ ∀ z j,
      (T.basis z j).val (C.sliceClass (H.height (c z).val) f) = 0 := by
  rw [doubleZeroTests, Submodule.mem_iInf]
  constructor
  · exact fun h z j => mem_localDoubleZero.mp (h (H.height (c z).val)) z j
  · intro h y
    refine mem_localDoubleZero.mpr fun z j => ?_
    change (T.basis z j).val (C.sliceClass y f) = 0
    rw [C.slice_basis T H c ht, h z j, mul_zero]

/-- Equivalently, all regular orbital integrals vanish as germs at the translates. -/
theorem doubleZeroTests_germs (f : C.compactTests) :
    f ∈ C.doubleZeroTests T ↔ ∀ z, ∀ᶠ i in classFilter H.parameter.index (c z).val,
      H.ordinary.eval i (C.values (C.includeCompact f)) = 0 := by
  rw [doubleZeroTests, Submodule.mem_iInf]
  constructor
  · intro h z
    have hz := (T.mem_doubleZeroSpace _).mp (h (H.height (c z).val)) z
    rw [ht] at hz
    filter_upwards [H.ordinary.eventually_component (C.values (C.includeCompact f)) (c z).val,
      hz] with i hi hi'
    exact hi.symm.trans hi'
  · intro h y
    refine (T.mem_doubleZeroSpace _).mpr fun z => ?_
    rw [ht]
    filter_upwards [h z] with i hi
    change H.ordinary.row i (sourceComponent X y (C.values (C.includeCompact f))) = 0
    rw [Evaluations.eval_component, hi, mul_zero]

end Langlands.Stabilization.Geometric.SourceCentre
