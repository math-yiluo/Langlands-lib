import Langlands.Endoscopy.GeometricTransfer.ArchJetGenerators
import Langlands.Endoscopy.GeometricTransfer.KClassPartition
import Langlands.Endoscopy.GeometricTransfer.KChamberDecomposition

/-! # Real geometric distribution spaces from individual chamber presentations -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer
open scoped RealStable RealStable.Classes ArchOrbital.Chamber

namespace ArchOrbital.Chamber.Presentation
attribute [local instance] finite dim
variable {A : ArchOrbital.{0,0,0}} {S : Set A.X} (P : Presentation A S)

abbrev Sample := SampleIndex P.charts

theorem countable_sample : Countable P.Sample := countable_sampleIndex P.charts

/-- The regular ray of a sample chosen at a specified order. -/
def direction (j : P.Sample) : A.Ray := (P.charts j.2.1).ray j.2.2.val

theorem over_sample (j : P.Sample) : (P.direction j).Over S :=
  P.ray_over j.2.1 j.2.2.val

theorem form_sample (j : P.Sample) : P.coefficients.form j = (P.direction j).read j.1 := rfl

theorem separates : Function.Injective (Ray.coordinates P.direction P.over_sample) := by
  intro x y h
  apply P.coefficients.closed.injective
  funext j
  exact congrFun h (j, j.1)

theorem bounded (d : A.supported S) : ∃ N : ℕ, ∀ x : A.Q,
    (∀ j : P.Sample, j.1 ≤ N → (P.direction j).read j.1 x = 0) → d.val x = 0 :=
  P.coefficients.bounded (fun j : P.Sample => j.1) d

end ArchOrbital.Chamber.Presentation

namespace RealStable

/-- Chamber presentations are required only at the realized stable classes. -/
structure Chambers (Y : RealStable) (U : Set Y.points) where
  classes : Y.Classes U
  chart : ∀ i, ArchOrbital.Chamber.Presentation Y.orbital (Y.locus (classes.piece i))

namespace Chambers
variable {Y : RealStable} {U : Set Y.points} (P : Y.Chambers U)

abbrev Sample := Σ i, (P.chart i).Sample

theorem countable_sample : Countable P.Sample := by
  let _ : ∀ i, Countable (P.chart i).Sample := fun i => (P.chart i).countable_sample
  unfold Sample
  infer_instance

/-- Combine the actual Taylor samples of the class germs using the cutoff decomposition. -/
def coefficients : ArchOrbital.Coefficients.{0,0,0,0} Y.orbital (Y.locus U) :=
  (P.classes.target.stablePartition Y.k Y.T).coefficients (fun i => (P.chart i).coefficients)

def form (j : P.Sample) : Y.SI →L[ℂ] ℂ := ((P.chart j.1).direction j.2).read j.2.1

theorem coefficients_form (j : P.Sample) : P.coefficients.form j = P.form j := rfl

theorem span_form : Submodule.span ℂ (Set.range P.form) = Y.stableOver U := P.coefficients.span_form

theorem bounded (d : Y.stableOver U) : ∃ N : ℕ, ∀ x : Y.SI,
    (∀ j : P.Sample, j.2.1 ≤ N → P.form j x = 0) → d.val x = 0 :=
  P.coefficients.bounded (fun j : P.Sample => j.2.1) d

theorem pull_iff {Y' : RealStable} (U' : Set Y'.points) (L : Y'.SI →L[ℂ] Y.SI) :
    (∀ d : Y.stableOver U, d.val.comp L ∈ Y'.stableOver U') ↔
      ∀ j, (P.form j).comp L ∈ Y'.stableOver U' :=
  P.coefficients.pull_iff (Y'.locus U') L

end Chambers
end RealStable

namespace KDiagram
variable {K : MW.KSpace} {C : KOrbital.Data K} (Z : KDiagram C)

/-- Single-class presentations on the source and each target of the Levi diagram. -/
structure Chambers (s : K.points) where
  U : ∀ i, Set (Z.stable i).points
  V : ∀ e r, Set (Z.auxiliary e r).points
  reps : ∀ i, OrbitRepresentatives (K.θ i) (KOrbital.part (KOrbital.stableSemisimpleClass K s) i)
  source : ArchOrbital.Chamber.Presentation (KOrbital.invariant C)
    (KOrbital.locus (KOrbital.stableSemisimpleClass K s))
  stable : ∀ i, (Z.stable i).Chambers (U i)
  aux : ∀ e r, (Z.auxiliary e r).Chambers (V e r)

namespace Chambers
variable {Z} {s : K.points} (P : Z.Chambers s)

def fibers : Z.StableFibers s where
  U := P.U
  V := P.V
  reps := P.reps
  source := P.source.coefficients
  stable i := (P.stable i).coefficients
  aux e r := (P.aux e r).coefficients

/-- The three support tests on the sampled derivatives of the individual classes. -/
structure OnSamples : Prop where
  relevant : ∀ e r j, ((P.stable (Z.pair e r)).form j).comp (Z.restrict e r) ∈
    (Z.upper e).stableOver (P.U (Z.top e))
  irrelevant : ∀ e r j, ((P.aux e r).form j).comp (Z.auxRestrict e r) ∈
    (Z.upper e).stableOver (P.U (Z.top e))
  action : ∀ i (g : Z.aut i) j, ((P.stable i).form j).comp (Z.action i g) ∈
    (Z.stable i).stableOver (P.U i)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

theorem compatible_iff : P.fibers.Compatible ↔ P.OnSamples := by
  constructor
  · intro h
    exact ⟨fun e r => ((P.stable (Z.pair e r)).pull_iff _ (Z.restrict e r)).mp (h.relevant e r),
      fun e r => ((P.aux e r).pull_iff _ (Z.auxRestrict e r)).mp (h.irrelevant e r),
      fun i g => ((P.stable i).pull_iff _ (Z.action i g)).mp (h.action i g)⟩
  · intro h
    exact ⟨fun e r => ((P.stable (Z.pair e r)).pull_iff _ (Z.restrict e r)).mpr (h.relevant e r),
      fun e r => ((P.aux e r).pull_iff _ (Z.auxRestrict e r)).mpr (h.irrelevant e r),
      fun i g => ((P.stable i).pull_iff _ (Z.action i g)).mpr (h.action i g)⟩

variable {R : ∀ e i, (C i).Rows (Z.upper e).E} (H : Z.RawMatches R)
  (A : P.fibers.ClassCharts R) (data : ∀ j, P.fibers.RayData R (P.source.direction j))

/-- It suffices to invert the regular matching equations on the sampled source rays. -/
def directions : P.fibers.Directions H.transfer :=
  P.fibers.directionsOfRows R H.transfer P.source.direction P.source.over_sample
    P.source.separates data H.isTransfer

include data in
theorem injective : Function.Injective (P.fibers.localTests H.transfer (H.matching P.fibers A)) :=
  P.fibers.localTests_injective H.transfer (H.matching P.fibers A) (P.directions H data)

abbrev topClasses (e : Z.E) := (P.stable (Z.top e)).classes

include data in
theorem exists_class_sum [Fintype Z.E] (δ : P.fibers.sourceDist.Space) :
    ∃ d : ∀ e i, (P.topClasses e).term i, δ = ∑ e, ∑ i,
      P.fibers.classTransfer P.topClasses H.transfer (H.matching P.fibers A) e i (d e i) :=
  P.fibers.exists_class_sum P.topClasses H.transfer (H.matching P.fibers A)
    (P.injective H A data) δ

end Chambers
end KDiagram
end Langlands.Endoscopy.GeometricTransfer
