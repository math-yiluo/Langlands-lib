import Langlands.Analysis.OperatorTraceProof
import Langlands.Representation.Archimedean.MatrixTensorAction
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.SmoothVectorsLie

/-! # Tensoring regular characters with finite-dimensional representations -/

noncomputable section

open MeasureTheory
open Langlands.Analysis.Meromorphic Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped BigOperators ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive

section MatrixTrace

variable {G : Type*} [Group G] [TopologicalSpace G]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "H" => PiLp 2 (fun _ : ι => E)

private theorem traceClass_sum {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {J : Type*} (s : Finset J) (A : J → V →L[ℂ] V)
    (hA : ∀ j ∈ s, IsTraceClass (A j)) :
    IsTraceClass (∑ j ∈ s, A j) ∧ operatorTrace (∑ j ∈ s, A j) = ∑ j ∈ s, operatorTrace (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [operatorTrace_zero] using isTraceClass_zero (E := V)
  | insert j s hj ih =>
      have h := ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
      have ht := hA j (Finset.mem_insert_self j s)
      simp only [Finset.sum_insert hj]
      exact ⟨isTraceClass_add _ _ ht h.1, by rw [operatorTrace_add _ _ ht h.1, h.2]⟩

/-- The integrated diagonal tensor action has trace the sum of the traces of its
diagonal blocks. All the blocks are tested against the corresponding matrix entries. -/
theorem hasTraceOn_matrixTensorAction (σ : G →* Matrix ι ι ℂ) (π : G →* (E →L[ℂ] E))
    (S : Subgroup G) [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) (f : G → ℂ) (c : ι → ι → ℂ)
    (h : ∀ i j, HasTraceOn π S μ (fun g => f g * σ g i j) (c i j)) :
    HasTraceOn (matrixTensorAction σ π) S μ f (∑ i, c i i) := by
  choose T hT htrace hint using h
  let inc (i : ι) : E →L[ℂ] H := piInclude (Fib := fun _ : ι => E) i
  let proj (j : ι) : H →L[ℂ] E := PiLp.proj 2 (fun _ : ι => E) j
  let block (i j : ι) : H →L[ℂ] H := (inc i ∘L T i j) ∘L proj j
  have hinc (i j : ι) (x : E) : inc i x j = if j = i then x else 0 := by
    change (Pi.single i x : ι → E) j = _
    rw [Pi.single_apply]
  have hcomp (i j : ι) : proj j ∘L inc i = if j = i then ContinuousLinearMap.id ℂ E else 0 := by
    ext x
    by_cases hji : j = i <;> simp [proj, hinc, hji]
  have hblock (i j : ι) := operatorTraceCyclicity E H (T i j) (inc i) (proj j) (hT i j)
  have hd (i j : ι) : operatorTrace (block i j) = if j = i then c i j else 0 := by
    change operatorTrace ((inc i ∘L T i j) ∘L proj j) = _
    rw [(hblock i j).2.2, hcomp]
    by_cases hji : j = i <;> simp [hji, htrace, operatorTrace_zero]
  have hr (i : ι) := traceClass_sum Finset.univ (block i) (fun j _ => (hblock i j).1)
  have hall := traceClass_sum Finset.univ (fun i => ∑ j, block i j) (fun i _ => (hr i).1)
  refine ⟨∑ i, ∑ j, block i j, hall.1, ?_, ?_⟩
  · rw [hall.2]
    simp [fun i => (hr i).2, hd]
  · intro x
    let b (i j : ι) (g : S) : E := (f (g : G) * σ (g : G) i j) • π (g : G) (x j)
    have hb (i j : ι) : Integrable (b i j) μ := (hint i j (x j)).1
    have hbi (i j : ι) : Integrable (fun g => inc i (b i j g)) μ := (inc i).integrable_comp (hb i j)
    have hfun : (fun g : S => f (g : G) • matrixTensorAction σ π (g : G) x) =
        fun g => ∑ i, ∑ j, inc i (b i j g) := by
      funext g
      ext k
      have hsum (A : ι → H) : (∑ i, A i) k = ∑ i, A i k := map_sum (proj k) _ _
      simp only [PiLp.smul_apply, matrixTensorAction_apply, Finset.smul_sum, smul_smul,
        hsum, hinc]
      symm
      rw [Finset.sum_eq_single k (fun i _ hi => by simp [Ne.symm hi]) (by simp)]
      simp [b]
    rw [hfun]
    refine ⟨integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hbi i j)), ?_⟩
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hbi i j))]
    simp only [sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hbi i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (congrArg (inc i) (hint i j (x j)).2).trans ((inc i).integral_comp_comm (hb i j)).symm

end MatrixTrace

namespace HilbertRepresentation

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G]
  (F : HilbertRepresentation.{v, w} G) [FiniteDimensional ℂ F.Space]

local notation "b" => stdOrthonormalBasis ℂ F.Space

/-- The matrix of a finite-dimensional representation in its standard orthonormal basis. -/
def finiteDimensionalMatrix : G →* Matrix (Fin (Module.finrank ℂ F.Space))
    (Fin (Module.finrank ℂ F.Space)) ℂ :=
  (LinearMap.toMatrixAlgEquiv (b).toBasis).toMonoidHom.comp
    (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp F.action)

theorem finiteDimensionalMatrix_apply (g : G) (i j : Fin (Module.finrank ℂ F.Space)) :
    F.finiteDimensionalMatrix g i j = (b).repr (F.action g (b j)) i := by
  change LinearMap.toMatrix (b).toBasis (b).toBasis (F.action g).toLinearMap i j = _
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply]
  rfl

theorem continuous_finiteDimensionalMatrix : Continuous F.finiteDimensionalMatrix := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [finiteDimensionalMatrix_apply]
  exact (PiLp.continuous_apply 2 _ i).comp
    ((b).repr.continuous.comp (F.continuous_action.comp (continuous_id.prodMk continuous_const)))

/-- Realize the Hilbert tensor of `π` and the finite-dimensional representation `F`
as a finite Hilbert sum of copies of the space of `π`. -/
def tensorFiniteDimensional (π : HilbertRepresentation.{v, u} G) :
    HilbertRepresentation.{v, u} G where
  Space := PiLp 2 (fun _ : Fin (Module.finrank ℂ F.Space) => π.Space)
  action := matrixTensorAction F.finiteDimensionalMatrix π.action
  continuous_action := continuous_matrixTensorAction _ _ F.continuous_finiteDimensionalMatrix
    π.continuous_action

end HilbertRepresentation

namespace RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- All vectors of a finite-dimensional Hilbert representation are smooth and `K`-finite. -/
theorem harishChandraSpace_eq_top_of_finiteDimensional (F : HilbertRepresentation.{v, w} G)
    [FiniteDimensional ℂ F.Space] : harishChandraSpace R F.toFrechet = ⊤ := by
  let W := harishChandraSpace R F.toFrechet
  let : FiniteDimensional ℂ F.toFrechet.Space := ‹FiniteDimensional ℂ F.Space›
  have hW : IsClosed (W : Set F.toFrechet.Space) := W.closed_of_finiteDimensional
  exact SetLike.coe_injective ((hW.closure_eq.symm).trans (dense_harishChandraSpace R F.toFrechet).closure_eq)

variable (F : HilbertRepresentation.{v, w} G) [FiniteDimensional ℂ F.Space]

local notation "b" => stdOrthonormalBasis ℂ F.Space

local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

private theorem contMDiff_finiteDimensionalMatrix (i j : Fin (Module.finrank ℂ F.Space)) :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (fun g => F.finiteDimensionalMatrix g i j) := by
  let coord : StrongDual ℂ F.toFrechet.Space :=
    PiLp.proj 2 (fun _ : Fin (Module.finrank ℂ F.Space) => ℂ) i ∘L
      (b).repr.toContinuousLinearEquiv.toContinuousLinearMap
  let v : F.toFrechet.Space := b j
  have hv : v ∈ smoothVectorsFrechet R F.toFrechet := by
    have h : v ∈ harishChandraSpace R F.toFrechet := by
      simp only [R.harishChandraSpace_eq_top_of_finiteDimensional F, Submodule.mem_top]
    exact (mem_harishChandraSpace_iff R F.toFrechet _).mp h |>.2
  have he : (fun g => F.finiteDimensionalMatrix g i j) = orbitCoefficientFrechet R F.toFrechet coord v [] := by
    funext g
    rw [HilbertRepresentation.finiteDimensionalMatrix_apply]
    rfl
  rw [he]
  exact contMDiff_orbitCoefficientFrechet hv coord []

/-- The pointwise trace of a finite-dimensional representation is smooth. -/
theorem contMDiff_trace_finiteDimensionalMatrix :
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞
      (fun g => Matrix.trace (F.finiteDimensionalMatrix g)) := by
  simpa only [Matrix.trace, Matrix.diag_apply] using
    contMDiff_finsetSum (t := Finset.univ) (fun i _ => R.contMDiff_finiteDimensionalMatrix F i i)

/-- The finite tensor character identity holds on tests supported in any set
where the seed has a trace density. -/
theorem hasTraceOn_tensorFiniteDimensional_of_tsupport_subset
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    {π : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ}
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} {Θ : R.zeroGroup → ℂ} {V : Set G}
    (hΘ : ∀ f : TestFunction R χ, tsupport f.val ⊆ V →
      Integrable (fun g : R.zeroGroup => f.val g * Θ g) μ ∧
        HasTraceOn π.action R.zeroGroup μ f.val (∫ g : R.zeroGroup, f.val g * Θ g ∂μ))
    (f : TestFunction R χ) (hf : tsupport f.val ⊆ V) :
    Integrable (fun g : R.zeroGroup => f.val g *
      (Θ g * Matrix.trace (F.finiteDimensionalMatrix (g : G)))) μ ∧
      HasTraceOn (F.tensorFiniteDimensional π).action R.zeroGroup μ f.val
        (∫ g : R.zeroGroup, f.val g * (Θ g * Matrix.trace (F.finiteDimensionalMatrix (g : G))) ∂μ) := by
  let weighted (i j : Fin (Module.finrank ℂ F.Space)) : TestFunction R χ := by
    obtain ⟨hf₁, hf₂⟩ := (R.mem_testFunction_of_fullSlice h₀ hs).mp f.property
    refine ⟨fun g => f.val g * F.finiteDimensionalMatrix g i j, ?_⟩
    exact (R.mem_testFunction_of_fullSlice h₀ hs).mpr ⟨
      contDiff_mul.comp_contMDiff (hf₁.prodMk_space (R.contMDiff_finiteDimensionalMatrix F i j)),
      hf₂.mul_right⟩
  have hw (i j : Fin (Module.finrank ℂ F.Space)) :
      tsupport (weighted i j).val ⊆ V := tsupport_mul_subset_left.trans hf
  have hsum (g : R.zeroGroup) :
      f.val g * (Θ g * Matrix.trace (F.finiteDimensionalMatrix (g : G))) =
        ∑ i, (weighted i i).val g * Θ g := by
    change f.val g * (Θ g * Matrix.trace (F.finiteDimensionalMatrix (g : G))) =
      ∑ i, (f.val g * F.finiteDimensionalMatrix (g : G) i i) * Θ g
    simp only [Matrix.trace, Matrix.diag, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [hsum]
  have hi (i : Fin (Module.finrank ℂ F.Space)) := (hΘ (weighted i i) (hw i i)).1
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  exact hasTraceOn_matrixTensorAction _ _ _ _ _ _ fun i j => (hΘ (weighted i j) (hw i j)).2

/-- For full-slice tests, tensoring with a finite-dimensional Hilbert representation
multiplies the regular character by its pointwise matrix trace. -/
theorem isRegularCharacterFunction_tensorFiniteDimensional
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    {π : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ}
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction π χ μ Θ) :
    IsRegularCharacterFunction (F.tensorFiniteDimensional π) χ μ
      (fun g => Θ g * Matrix.trace (F.finiteDimensionalMatrix (g : G))) := by
  have hc : Continuous (fun g : R.zeroGroup => Matrix.trace (F.finiteDimensionalMatrix (g : G))) :=
    (R.contMDiff_trace_finiteDimensionalMatrix F).continuous.comp continuous_subtype_val
  have htrace (f : TestFunction R χ) :=
    R.hasTraceOn_tensorFiniteDimensional_of_tsupport_subset F h₀ hs (V := Set.univ)
      (fun q _ => ⟨hΘ.2.1 q.val q.property, hΘ.2.2 q.val q.property⟩) f (Set.subset_univ _)
  exact ⟨hΘ.1.mul hc.continuousOn, fun f hf => (htrace ⟨f, hf⟩).1,
    fun f hf => (htrace ⟨f, hf⟩).2⟩

end RealReductiveGroup

end Langlands.RealReductive
