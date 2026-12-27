import Langlands.Endoscopy.EllipticSL2.CayleyCoordinates
import Langlands.Endoscopy.EllipticSL2.RealProductSampling
import Langlands.Global.GlobalCompletionWeakApproximation

/-! # Weak approximation for regular samples with finite-place conditions -/

noncomputable section
open scoped QuadraticAlgebra Topology
open Langlands.Global NumberField.InfinitePlace

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
attribute [local instance high] torusTopology
set_option autoImplicit false

abbrev RealPlace (K : Type) [Field K] [NumberField K] :=
  {v : NumberField.InfinitePlace K // v.IsReal}

variable {K : Type} [Field K] [NumberField K] {I : Type*}
  (r : I ↪ RealPlace K) (S : Finset (FinitePlace K))

def embedding (i : I) : K →+* ℝ := embedding_of_isReal (r i).property

abbrev Scalars (S : Finset (FinitePlace K)) := ∀ v : S, FiniteCompletion K v.val
abbrev Coordinates (S : Finset (FinitePlace K)) :=
  ∀ v : S, FiniteCompletion K v.val × FiniteCompletion K v.val

/-- The mixed diagonal with the specified real embeddings. -/
def mixed (x : K) : (I → ℝ) × Scalars S :=
  (fun i => embedding r i x, fun v => algebraMap K (FiniteCompletion K v.val) x)

theorem dense_mixed : DenseRange (mixed r S) := by
  classical
  let p (a : (∀ v : NumberField.InfinitePlace K, v.Completion) × Scalars S) :
      (I → ℝ) × Scalars S :=
    (fun i => Completion.extensionEmbeddingOfIsReal (r i).property (a.1 (r i).val), a.2)
  have hp : Function.Surjective p := by
    rintro ⟨b, c⟩
    let t : RealPlace K → ℝ := Function.extend r b 0
    choose u hu using fun w : RealPlace K =>
      Completion.surjective_extensionEmbeddingOfIsReal w.property (t w)
    refine ⟨⟨fun v => if h : v.IsReal then u ⟨v, h⟩ else 0, c⟩, Prod.ext ?_ rfl⟩
    funext i
    dsimp only [p]
    rw [dite_eq_left (r i).property]
    exact (hu (r i)).trans (r.injective.extend_apply b 0 i)
  have hc : Continuous p :=
    (continuous_pi fun i => (Completion.isometry_extensionEmbeddingOfIsReal
      (r i).property).continuous.comp ((continuous_apply (r i).val).comp continuous_fst)).prodMk
        continuous_snd
  have he : p ∘ numberFieldFiniteCompletionDiagonal K S = mixed r S := by
    funext x
    refine Prod.ext ?_ rfl
    funext i
    change Completion.extensionEmbeddingOfIsReal (r i).property
      ((WithAbs.equiv (r i).val.1).symm x : (r i).val.Completion) = embedding r i x
    rw [Completion.extensionEmbeddingOfIsReal_coe, RingEquiv.apply_symm_apply]
    rfl
  rw [← he]
  exact hp.denseRange.comp (denseRange_numberFieldFiniteCompletionDiagonal K S) hc

def radicands (d : K) (i : I) : ℝ := embedding r i d

abbrev FinitePoints (d : K) (S : Finset (FinitePlace K)) :=
  ∀ v : S, Torus (algebraMap K (FiniteCompletion K v.val) d)

variable {d : K}

def atReal (z : Torus d) : Points (radicands r d) := fun i => mapTorus (embedding r i) d z

def atFinite (z : Torus d) : Coordinates S :=
  fun v => Cayley.coords (mapTorus (algebraMap K (FiniteCompletion K v.val)) d z)

/-- Real projections of regular global points subject to one joint condition
on their coordinates at a finite family of finite places. -/
def globalSamples (d : K) (W : Set (Coordinates S)) : Set (Points (radicands r d)) :=
  {y | ∃ z : Torus d, z.val.val.im ≠ 0 ∧ atFinite S z ∈ W ∧ atReal r z = y}

theorem globalSamples_regular (d : K) (W : Set (Coordinates S)) :
    ∀ y ∈ globalSamples r S d W, ∀ i, (y i).val.val.im ≠ 0 := by
  rintro _ ⟨z, hz, _, rfl⟩ i
  exact (map_ne_zero (embedding r i)).mpr hz

def finiteFormula (d : K) (x : Scalars S) : Coordinates S :=
  fun v => Cayley.formula (algebraMap K (FiniteCompletion K v.val) d) (x v)

private local instance (v : FinitePlace K) : CharZero (FiniteCompletion K v) :=
  charZero_of_injective_algebraMap (algebraMap K (FiniteCompletion K v)).injective

theorem finite_nhds (hd : d ≠ 0) (w : FinitePoints d S) (hw : ∀ v, (w v).val.val.im ≠ 0)
    {W : Set (Coordinates S)} (hW : W ∈ 𝓝 (fun v => Cayley.coords (w v))) :
    finiteFormula S d ⁻¹' W ∈ 𝓝 (fun v => Cayley.param (w v)) := by
  have he (v : S) := Cayley.inverse
    ((map_ne_zero (algebraMap K (FiniteCompletion K v.val))).mpr hd) (w v) (hw v)
  have hc : ContinuousAt (finiteFormula S d) (fun v => Cayley.param (w v)) :=
    continuousAt_pi.mpr fun v =>
      (Cayley.continuousAt_formula (he v).1).comp (f := fun a : Scalars S => a v)
        (continuous_apply v).continuousAt
  apply hc.preimage_mem_nhds
  rwa [show finiteFormula S d (fun v => Cayley.param (w v)) =
    (fun v => Cayley.coords (w v)) from funext fun v => (he v).2]

variable [Fact (¬ IsSquare d)] [∀ i, Fact (¬ IsSquare (radicands r d i))]

theorem atReal_point (x : K) : atReal r (Cayley.point d x (Cayley.den_ne d x)) =
    (fun i => cayley (radicands r d i) (embedding r i x)) := by
  funext i
  rw [atReal, Cayley.map_point, ← Cayley.point_eq_cayley]
  rfl

omit [∀ i, Fact (¬ IsSquare (radicands r d i))] in
theorem atFinite_point (x : K) : atFinite S (Cayley.point d x (Cayley.den_ne d x)) =
    finiteFormula S d (fun v => algebraMap K (FiniteCompletion K v.val) x) := by
  funext v
  rw [atFinite, Cayley.map_point, Cayley.coords_point]
  rfl

/-- Even after imposing simultaneous finite-place neighbourhood conditions, the
regular global points project densely to the selected real elliptic factors. -/
theorem dense_globalSamples [Finite I] [Nonempty I] (w : FinitePoints d S)
    (hw : ∀ v, (w v).val.val.im ≠ 0) {W : Set (Coordinates S)}
    (hW : W ∈ 𝓝 (fun v => Cayley.coords (w v))) : Dense (globalSamples r S d W) := by
  apply dense_iff_inter_open.mpr
  intro U hU hn
  let D := radicands r d
  let c : (I → ℝ) → Points D := fun y i => cayley (D i) (y i)
  have hc : Continuous c := continuous_pi fun i => (cayley_continuous (D i)).comp (continuous_apply i)
  have hr : DenseRange c := DenseRange.piMap fun i => Cayley.denseRange_cayley (D i)
  have ho := hU.inter (open_regularLocus D)
  obtain ⟨b, hb⟩ := hr.exists_mem_open ho ((dense_regularLocus D).inter_open_nonempty U hU hn)
  have hd : d ≠ 0 := by
    intro he
    exact (Fact.out : ¬ IsSquare d) ⟨0, by simp [he]⟩
  have h1 := hc.continuousAt.preimage_mem_nhds (ho.mem_nhds hb)
  have h2 := finite_nhds S hd w hw hW
  obtain ⟨x, hx⟩ := (dense_mixed r S).mem_nhds (prod_mem_nhds h1 h2)
  let z := Cayley.point d x (Cayley.den_ne d x)
  have hy : atReal r z ∈ U ∩ regularLocus D := by
    unfold z
    rw [atReal_point]
    exact hx.1
  refine ⟨_, hy.1, z, ?_, ?_, rfl⟩
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact (map_ne_zero (embedding r i)).mp (hy.2 i)
  · unfold z
    rw [atFinite_point]
    exact hx.2

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
