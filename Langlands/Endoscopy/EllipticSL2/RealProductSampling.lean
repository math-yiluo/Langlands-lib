import Langlands.Endoscopy.EllipticSL2.RealProductFibres
import Mathlib.Topology.Instances.Rat

/-! # Simultaneous regular sampling on real norm-one tori -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups Topology
open Filter MeasureTheory Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
open Cone
attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup extensionTopology
set_option autoImplicit false

/-- The unit `1 + xη` whose Hilbert image gives the Cayley curve. -/
def lineUnit (d : ℝ) [Fact (¬ IsSquare d)] (x : ℝ) : (Extension d)ˣ :=
  have h : IsUnit (⟨1,x⟩ : Extension d) := by
    rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, isUnit_iff_ne_zero]
    simpa [QuadraticAlgebra.norm_def, pow_two, mul_assoc] using cayley_den_ne_zero d x
  h.unit

theorem lineUnit_hilbert (d : ℝ) [Fact (¬ IsSquare d)] (x : ℝ) :
    hilbertMap d (lineUnit d x) = cayley d x := by
  have h := (hilbertPlane_apply (lineUnit d x)).symm
  apply Subtype.ext
  apply Units.ext
  apply QuadraticAlgebra.ext
  · refine (congrArg Prod.fst h).trans ?_
    change (hilbertPlane d (1,x)).1 = (cayley d x).val.val.re
    simp [hilbertPlane, cayley_re, QuadraticAlgebra.norm_def, pow_two, mul_assoc]
  · refine (congrArg Prod.snd h).trans ?_
    change (hilbertPlane d (1,x)).2 = (cayley d x).val.val.im
    simp [hilbertPlane, cayley_im, QuadraticAlgebra.norm_def, pow_two, mul_assoc, two_mul]

variable {I J : Type*} {d : I → ℝ}

def regularLocus (d : I → ℝ) : Set (Points d) := {y | ∀ i, (y i).val.val.im ≠ 0}

theorem open_regularLocus [Finite I] (d : I → ℝ) : IsOpen (regularLocus d) := by
  rw [regularLocus, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne_fun ((coords_continuous (d i)).snd.comp (continuous_apply i)) continuous_const

/-- Projection from the product of the quadratic unit groups. -/
def hilbert (d : I → ℝ) (x : ∀ i, (Extension (d i))ˣ) : Points d :=
  fun i => hilbertMap (d i) (x i)

variable [∀ i, Fact (¬ IsSquare (d i))]

theorem dense_regularLocus (d : I → ℝ) [∀ i, Fact (¬ IsSquare (d i))] :
    Dense (regularLocus d) := by
  refine Dense.mono ?_ (dense_pi (s := fun i => {w : Torus (d i) | w.val.val.im ≠ 0})
    Set.univ (fun i _ => dense_regular (d i)))
  exact fun _ hw i => hw i (Set.mem_univ i)

/-- A dense family of units still samples densely after discarding every tuple
with even one singular projection. -/
theorem dense_hilbert_regular [Finite I] {U : Set (∀ i, (Extension (d i))ˣ)} (hU : Dense U) :
    Dense (hilbert d '' U ∩ regularLocus d) := by
  have hc : Continuous (hilbert d) :=
    continuous_pi fun i => (hilbertMap_continuous (d i)).comp (continuous_apply i)
  have hs : Function.Surjective (hilbert d) := by
    intro z
    choose y hy using fun i => hilbertMap_surjective (z i)
    exact ⟨y, funext hy⟩
  exact (hs.denseRange.dense_image hc hU).inter_of_isOpen_right
    (dense_regularLocus d) (open_regularLocus d)

/-- One rational parameter shared by all the factors. -/
def diagonal (z : Points d) (q : ℚ) : Points d :=
  fun i => z i * cayley (d i) (q : ℝ)

theorem diagonal_hilbert (x : ∀ i, (Extension (d i))ˣ) (q : ℚ) :
    diagonal (hilbert d x) q = hilbert d (fun i => x i * lineUnit (d i) q) := by
  funext i
  simp only [diagonal, hilbert, map_mul, lineUnit_hilbert]

theorem diagonal_regular {z : Points d} (hz : ∀ i, (z i).val.val.im = 0)
    {q : ℚ} (hq : q ≠ 0) : diagonal z q ∈ regularLocus d := by
  intro i
  have hr : (z i).val.val.re ≠ 0 := fun h => (z i).val.ne_zero (QuadraticAlgebra.ext h (hz i))
  change ((z i).val.val * (cayley (d i) q).val.val).im ≠ 0
  rw [QuadraticAlgebra.im_mul, hz i, cayley_im]
  simpa using mul_ne_zero hr (div_ne_zero (mul_ne_zero two_ne_zero (Rat.cast_ne_zero.mpr hq))
    (cayley_den_ne_zero (d i) q))

theorem diagonal_tendsto (z : Points d) : Tendsto (diagonal z) (𝓝[≠] 0) (𝓝 z) := by
  have hc : Continuous (diagonal z) := continuous_pi fun i =>
    continuous_const.mul ((cayley_continuous (d i)).comp Rat.continuous_coe_real)
  have h0 : diagonal z 0 = z := by ext i : 1; simp [diagonal]
  simpa only [h0] using (hc.continuousWithinAt (x := (0 : ℚ)) (s := {0}ᶜ)).tendsto

variable {z : J → Points d} (hz : ∀ j i, (z j i).val.val.im = 0)

/-- Union of the punctured rational curves through the prescribed tuples. -/
def rationalSamples (z : J → Points d) : Set (Points d) :=
  {y | ∃ j q, q ≠ 0 ∧ diagonal (z j) q = y}

include hz in
theorem rationalSamples_regular : ∀ y ∈ rationalSamples z, ∀ i, (y i).val.val.im ≠ 0 := by
  rintro _ ⟨j, q, hq, rfl⟩
  exact diagonal_regular (hz j) hq

theorem mem_closure_rationalSamples (z : J → Points d) (j : J) :
    z j ∈ closure (rationalSamples z) := by
  apply mem_closure_of_frequently_of_tendsto _ (diagonal_tendsto (z j))
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact ⟨j, q, hq, rfl⟩

variable [Fintype I] [DecidableEq I] [Fintype J] (A : Measures hz)
  [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] [∀ i, MeasurableSpace (Torus (d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (d i))) (t : I → ℝˣ) (hinj : Function.Injective z)
  (p : J → (I → Bool) → ℂ) (c : J → ℂ)

include hinj in
theorem orbital_rational_iff (L : I → ℂ) :
    Interpolates (pairedRows (rationalSamples z) (regular μ dt L t (rationalSamples z)))
      (Sum.elim (orbitalSum hz A p) (distribution z c)) ↔
      p = weights hz A (factors μ dt L t) c := by
  rw [orbital_iff hz A μ dt L t hinj _ (rationalSamples_regular hz)]
  exact and_iff_left fun j _ => mem_closure_rationalSamples z j

include hinj in
theorem genuine_rational_iff (a : I → ℝˣ) {u : I → ℝˣ} (ν : ∀ i, RegularMeasures (d i) (u i))
    (hu : ∀ i, u i ∉ normSubgroup (d i)) (hν : ∀ i w h, CompatibleOrbits (μ i) (dt i) (ν i w h))
    (σ : rationalSamples z → ∀ i, rootCover (d i)) (b : J → ∀ i, rootCover (d i))
    (hσ : ∀ r, project (genuine d) (σ r) = r.val) (hb : ∀ j, project (genuine d) (b j) = z j) :
    Interpolates (liftedRows (genuine d) (root a t ν (rationalSamples_regular hz) σ) σ)
      (liftedValues (genuine d) (orbitalSum hz A p) b c) ↔
      p = rootCoefficients a t μ dt hz A b c := by
  rw [genuine_iff (rationalSamples_regular hz) a t ν μ dt hu hν hz A hinj p c σ b hσ hb]
  exact and_iff_left fun j _ => mem_closure_rationalSamples z j

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows
