import Langlands.Endoscopy.EllipticSL2.RealProductFiniteSampling

/-! Interpolation of finite local distributions using regular global samples. -/

noncomputable section
open scoped QuadraticAlgebra Topology
open Filter MeasureTheory Langlands.Global Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
attribute [local instance high] torusTopology
attribute [local instance] torus_t2
set_option autoImplicit false

variable {K : Type} [Field K] [NumberField K] {I J Y : Type*}
  {S : Finset (FinitePlace K)} {d : K} {W : Set (Coordinates S)}

/-- Local norm-one tuples in the sampling region, including its singular points. -/
abbrev LocalRow (d : K) {S : Finset (FinitePlace K)} (W : Set (Coordinates S)) :=
  {w : FinitePoints d S // localCoords w ∈ W}

def localize (u : Row d W) : LocalRow d W :=
  ⟨fun v => mapTorus (algebraMap K (FiniteCompletion K v.val)) d u.val, u.property.2⟩

def rowCoords (w : LocalRow d W) := localCoords w.val

theorem rowCoords_localize (u : Row d W) : rowCoords (localize u) = finitePart u := rfl

variable (F : Y → LocalRow d W → ℂ)

/-- Continuity for the topology induced by the finite coordinates. -/
def LocalContinuous : Prop :=
  ∀ y w, Tendsto (F y) (comap rowCoords (𝓝 (rowCoords w))) (𝓝 (F y w))

theorem localContinuous_of_coordinates (G : Y → Coordinates S → ℂ)
    (hG : ∀ y (w : LocalRow d W), ContinuousAt (G y) (rowCoords w)) :
    LocalContinuous (d := d) (W := W) (fun y w => G y (rowCoords w)) :=
  fun y w => (hG y w).tendsto.comp tendsto_comap

def sample (y : Y) (u : Row d W) : ℂ := F y (localize u)

variable (hF : LocalContinuous F)

include hF in
theorem tendsto_sample (y : Y) (w : LocalRow d W) :
    Tendsto (sample F y) (comap finitePart (𝓝 (rowCoords w))) (𝓝 (F y w)) :=
  (hF y w).comp (show Tendsto (localize (d := d) (W := W)) _
    (comap rowCoords (𝓝 (rowCoords w))) from tendsto_comap_iff.mpr tendsto_comap)

include hF in
theorem sample_continuous : FiniteContinuous (sample F) :=
  fun y u => tendsto_sample F hF y (localize u)

variable [Fact (¬ IsSquare d)] (hW : IsOpen W)

/-- A simultaneous limit at one finite tuple already suffices for interpolation. -/
theorem interpolate_limit (E : Y → Row d W → ℂ) (w : FinitePoints d S)
    (hw : W ∈ 𝓝 (localCoords w)) (c : Y → ℂ)
    (hc : ∀ y, Tendsto (E y) (comap finitePart (𝓝 (localCoords w))) (𝓝 (c y))) :
    Interpolates E c := by
  let l := comap (finitePart (d := d) (W := W)) (𝓝 (localCoords w))
  have : NeBot l := finitePart_neBot w hw
  refine Interpolates.of_tendsto (l := l) (fun u => Finsupp.single u 1) fun y => ?_
  simpa only [Finsupp.linearCombination_single, one_smul] using hc y

theorem interpolate_coordinates (G : Y → Coordinates S → ℂ) (w : FinitePoints d S)
    (hw : W ∈ 𝓝 (localCoords w)) (hG : ∀ y, ContinuousAt (G y) (localCoords w)) :
    Interpolates (fun y (u : Row d W) => G y (finitePart u)) (fun y => G y (localCoords w)) :=
  interpolate_limit _ w hw _ fun y => (hG y).tendsto.comp tendsto_comap

include hW hF

theorem interpolate_local (w : LocalRow d W) :
    Interpolates (sample F) (fun y => F y w) :=
  interpolate_limit _ w.val (hW.mem_nhds w.property) _ fun y => tendsto_sample F hF y w

/-- Restricting the local rows to global regular samples preserves every finite relation. -/
theorem sample_iff (c : Y → ℂ) : Interpolates (sample F) c ↔ Interpolates F c := by
  constructor
  · intro h
    exact Interpolates.iff_relations.mpr fun s a ha =>
      Interpolates.iff_relations.mp h s a fun u => ha (localize u)
  · intro h
    refine Interpolates.iff_relations.mpr fun s a ha => Interpolates.iff_relations.mp h s a ?_
    exact fun w => Interpolates.iff_relations.mp (interpolate_local F hF hW w) s a ha

theorem interpolate_local_sum [Fintype J] (w : J → LocalRow d W) (a : J → ℂ) :
    Interpolates (sample F) (fun y => ∑ j, a j * F y (w j)) :=
  Interpolates.sum (b := fun j y => a j * F y (w j))
    fun j => (interpolate_local F hF hW (w j)).const_mul (a j)

/-- The measure may be carried by a separate parameter space. -/
theorem interpolate_local_integral {B : Type*} [MeasurableSpace B]
    (μ : Measure B) (w : B → LocalRow d W) (a : B → ℂ)
    (hi : ∀ y, Integrable (fun b => a b * F y (w b)) μ) :
    Interpolates (sample F) (fun y => ∫ b, a b * F y (w b) ∂μ) := by
  apply (sample_iff F hF hW _).mpr
  refine Interpolates.iff_relations.mpr fun s c hc => ?_
  have h := integral_finsetSum (μ := μ) Finset.univ
    (f := fun y : s => fun b => c y * (a b * F y.val (w b)))
    (fun y _ => (hi y.val).const_mul (c y))
  simp only [integral_const_mul] at h
  rw [← h]
  have he (b : B) : ∑ y : s, c y * (a b * F y.val (w b)) = 0 := by
    simp_rw [mul_left_comm _ (a b), ← Finset.mul_sum, hc (w b), mul_zero]
  simp_rw [he, integral_zero]

theorem local_products_iff [Fintype I] [Nonempty I] [Fintype J]
    (r : I ↪ RealPlace K) [∀ i, Fact (¬ IsSquare (radicands r d i))]
    (z : J → Points (radicands r d)) (hinj : Function.Injective z) (c : Y → J → ℂ) :
    Interpolates (products r (sample F) id) (fun x => distribution z (c x.2) x.1) ↔
      ∀ j, Interpolates F (fun y => c y j) := by
  rw [interpolation_iff r hW _ (sample_continuous F hF) z hinj c]
  exact forall_congr' fun _ => sample_iff F hF hW _

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
