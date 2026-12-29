import Langlands.Endoscopy.GeometricTransfer.ArchSchwartz
import Langlands.Endoscopy.GeometricTransfer.ArchCutoff
import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyNormalization

/-! # Regular Cartan evaluations and chambers for ordinary compactly supported tests -/

noncomputable section
open Filter Topology Classical
open scoped Manifold ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
open SimultaneousTransfer ArchTest
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe q
variable {𝔸 : Type} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)}
set_option maxHeartbeats 1200000

namespace Source
variable (T : Source R H P)

/-- A regular base has a sector containing an entire neighborhood of zero. -/
theorem regular_expansion (hx : T.x ∈ R.rhoCoverRegularSet H P) :
    ∃ (c : T.Cell) (a : ℂ), 0 ∈ T.imaginaryWalls.sector c.val ∧
      ∀ f : schwartzSubmodule T.d, ∀ᶠ z in 𝓝 (0 : R.cartanZeroLieAlgebra H),
        T.normalized (T.x * R.rhoCoverExp T.connected T.cartan T.pos z).val.1 f.val =
          a * (T.extend c.val f).value z := by
  have hy : T.x * R.rhoCoverExp T.connected T.cartan T.pos 0 ∈ R.rhoCoverRegularSet H P := by
    rwa [rhoCoverExp_zero, mul_one]
  have h0 : 0 ∈ T.imaginaryWalls.regular :=
    T.imaginary_regular_iff.self_of_nhds.mp (fun α ha _ => hy α ha)
  let c : T.Cell := ⟨T.imaginaryWalls.sign 0, 0, h0, rfl⟩
  have hv : 0 ∈ T.imaginaryWalls.sector c.val := ⟨h0, rfl⟩
  have hm : 0 ∈ T.directions c := T.directions_of_regular hv hy
  obtain ⟨a, _, ha⟩ := T.exists_normalization c
  refine ⟨c, a, hv, fun f => ?_⟩
  rw [← (T.directions_open c).nhdsWithin_eq hm]
  filter_upwards [ha, T.directions_regular c, self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (T.extend c.val f).sectorValue] with z he hr hd hs
  exact (he f.val).trans (congrArg (a * ·) ((hs hr hd.1).trans (one_mul _)))

theorem smooth_normalized (hx : T.x ∈ R.rhoCoverRegularSet H P) (f : schwartzSubmodule T.d) :
    ContDiffAt ℝ ∞ (fun z =>
      T.normalized (T.x * R.rhoCoverExp T.connected T.cartan T.pos z).val.1 f.val) 0 := by
  obtain ⟨c, a, _, h⟩ := T.regular_expansion hx
  exact (contDiffAt_const.mul (T.extend c.val f).contDiff.contDiffAt).congr_of_eventuallyEq (h f)

theorem continuousAt_normalized (hx : T.x ∈ R.rhoCoverRegularSet H P) (f : schwartzSubmodule T.d) :
    ContinuousAt (fun h => T.normalized h f.val) T.x.val.1 := by
  let p := fun z => (T.x * R.rhoCoverExp T.connected T.cartan T.pos z).val.1
  have hp : IsOpenMap p := (isOpenMap_mul_left T.x.val.1).comp
    (isOpenMap_cartanZeroExpToSubgroup T.connected T.cartan.1)
  have hz : p 0 = T.x.val.1 := by simp only [p, rhoCoverExp_zero, mul_one]
  rw [← hz]
  apply Tendsto.mono_left _ (hp.nhds_le 0)
  rw [tendsto_map'_iff]
  exact (T.smooth_normalized hx f).continuousAt

/-- Evaluation at a regular point is the degree-zero coefficient of the
normalized extension and therefore a continuous linear form in Schwartz tests. -/
theorem exists_regularForm (hx : T.x ∈ R.rhoCoverRegularSet H P) :
    letI := schwartzTopology T.d
    ∃ L : schwartzSubmodule T.d →L[ℂ] ℂ, ∀ f, L f = T.normalized T.x.val.1 f.val := by
  let _ := schwartzTopology T.d
  obtain ⟨c, a, hv, ha⟩ := T.regular_expansion hx
  let v : T.imaginaryWalls.sector c.val := ⟨0, hv⟩
  let w : Fin 0 → R.cartanZeroLieAlgebra H := Fin.elim0
  refine ⟨a • T.jet v 0 w, fun f => ?_⟩
  have hb := (ha f).self_of_nhds
  rw [rhoCoverExp_zero, mul_one] at hb
  rw [smul_apply, T.jet_eq v 0 w f (T.extend c.val f),
    iteratedFDeriv_zero_apply, hb, smul_eq_mul]

end Source

/-- A regular lift in a measured Cartan chart. The indexing includes all
compatible choices of the quotient measure. -/
structure RegularPoint (R : RealReductiveGroup 𝔸 G) where
  H : LieSubalgebra ℝ R.lieAlgebra
  P : Finset (H →ₗ[ℝ] ℂ)
  chart : Source R H P
  regular : chart.x ∈ R.rhoCoverRegularSet H P

namespace RegularPoint
variable (R) (hI : R.IsInnerType)
local notation "S" => R.zeroReductive hI
local notation "I" => 𝓘(ℝ, RealReductiveGroup.lieAlgebra (R.zeroReductive hI))
local instance : ChartedSpace (S).lieAlgebra R.zeroGroup := (S).expChartedSpace
local instance : LieGroup I ∞ R.zeroGroup := (S).lieGroup ∞

/-- The normalized row on compactly supported smooth functions. -/
def form (p : RegularPoint R) : (zeroTests R hI).tests →ₗ[ℂ] ℂ :=
  letI := schwartzTopology p.chart.d
  (p.chart.exists_regularForm p.regular).choose.toLinearMap.comp (zeroInclusion R hI p.chart.d)

theorem form_apply (p : RegularPoint R) (f : (zeroTests R hI).tests) :
    form R hI p f = p.chart.normalized p.chart.x.val.1 f.val :=
  (p.chart.exists_regularForm p.regular).choose_spec (zeroInclusion R hI p.chart.d f)

theorem continuous_form (p : RegularPoint R) :
    Continuous[(zeroTests R hI).topology, _] (form R hI p) := by
  let _ := (zeroTests R hI).topology
  let _ := schwartzTopology p.chart.d
  exact (p.chart.exists_regularForm p.regular).choose.continuous.comp
    (continuous_zeroInclusion R hI p.chart.d)

/-- The family of ordinary discriminant-normalized Cartan integrals with the
smooth test topology. Its `Q` is the quotient by their joint kernel. -/
def orbital (l : HaarFrame.{q}) := (zeroTests R hI).orbital l (form R hI)

theorem proj_eq_iff (l : HaarFrame.{q}) (f g : (zeroTests R hI).tests) :
    (orbital R hI l).proj f = (orbital R hI l).proj g ↔
      ∀ p : RegularPoint R, p.chart.normalized p.chart.x.val.1 f.val =
        p.chart.normalized p.chart.x.val.1 g.val := by
  refine ((orbital R hI l).tests.classOf_eq_iff f g).trans ?_
  change (∀ p : RegularPoint R, form R hI p f = form R hI p g) ↔ _
  exact forall_congr' fun p => by
    rw [form_apply, form_apply]

end RegularPoint

namespace Source
variable (T : Source R H P)

/-- Use the actual exponential translate at regular arguments. On the unused
singular arguments choose any regular translate on this same Cartan. -/
def regularIndex (z : R.cartanZeroLieAlgebra H) : RegularPoint R :=
  let y := T.x * R.rhoCoverExp T.connected T.cartan T.pos z
  if h : y ∈ R.rhoCoverRegularSet H P then ⟨H, P, { T with x := y }, h⟩
  else
    let hd := (dense_rhoCoverRegularSet_preimage_expChart T.connected T.cartan T.pos T.x).nonempty
    ⟨H, P, { T with x := T.x * R.rhoCoverExp T.connected T.cartan T.pos hd.choose }, hd.choose_spec⟩

/-- The regular Cartan family has chamber charts at every measured base,
including singular bases. -/
def orbitalRows (hI : R.IsInnerType) (l : HaarFrame.{q}) :
    T.Rows (RegularPoint.orbital R hI l) := by
  refine T.normalizedRows (zeroInclusion R hI T.d) (continuous_zeroInclusion R hI T.d)
    T.regularIndex (fun c f => ?_)
  filter_upwards [T.directions_regular c] with z hz
  let p : RegularPoint R :=
    ⟨H, P, { T with x := T.x * R.rhoCoverExp T.connected T.cartan T.pos z }, hz⟩
  have hi : T.regularIndex z = p := by
    dsimp only [regularIndex]
    rw [dite_eq_left hz]
  exact (congrArg (fun i => RegularPoint.form R hI i f) hi).trans
    (RegularPoint.form_apply R hI p f)

end Source
end Langlands.Endoscopy.GeometricTransfer.Cayley
