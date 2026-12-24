import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitLine

/-! # The pinned Whittaker equation for a regularized split wall -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  _root_.MeasureTheory Filter _root_.Topology Set ArchimedeanFactors
  WeylLift.Continuation

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {w : WeylLift P P}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ}
  {F : Type*} [RCLike F] {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P)
  {r : ℝ} {x : P.ComplexDual}

/-- Divide the coroot direction by the real dimension used to scale the local absolute value. -/
def wallVector (r : ℝ) : P.splitPart := r⁻¹ • p.H

theorem scale_wallVector (hr : 0 < r) : r • p.wallVector r = p.H :=
  smul_inv_smul₀ hr.ne' _

theorem wallVector_ne (hr : 0 < r) : p.wallVector r ≠ 0 := by
  obtain ⟨δ, _, hδ⟩ := p.normalized
  intro hz
  rw [← p.scale_wallVector hr, hz, smul_zero, map_zero] at hδ
  norm_num at hδ

theorem heightAlong (hw : ι sl2Weyl = w.rep) (hr : 0 < r) : w.HeightAlong (p.wallVector r) := by
  intro q
  obtain ⟨n, rfl⟩ := (p.projection hw).surjective q
  obtain ⟨t, rfl⟩ := p.coord.surjective n
  rw [p.projection_coord hw, p.quotient_height hw]
  apply Submodule.smul_mem
  rw [← p.scale_wallVector hr]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The affine line transverse to the scaled wall through a chosen base parameter. -/
def crossing (r : ℝ) (x : P.ComplexDual) (z : ℂ) : P.ComplexDual :=
  x + z • P.wallDirection (p.wallVector r)

theorem crossing_zero (r : ℝ) (x : P.ComplexDual) : p.crossing r x 0 = x := by
  rw [crossing, zero_smul, add_zero]

theorem crossing_eval (hr : 0 < r) (hx : x p.H = 0) (z : ℂ) :
    p.crossing r x z (p.wallVector r) = z := by
  have he : x (p.wallVector r) = 0 := by rw [wallVector, map_smul, hx, smul_zero]
  change P.wallEval (p.wallVector r) (x + z • P.wallDirection (p.wallVector r)) = z
  rw [map_add, map_smul, P.wallEval_direction (p.wallVector_ne hr), smul_eq_mul, mul_one]
  exact (congrArg (· + z) he).trans (zero_add z)

theorem crossing_parameter (hr : 0 < r) (hx : x p.H = 0) (z : ℂ) :
    p.crossing r x z p.H = (r : ℂ) * z := by
  calc
    _ = p.crossing r x z (r • p.wallVector r) := by rw [p.scale_wallVector hr]
    _ = _ := by rw [map_smul, p.crossing_eval hr hx, Complex.real_smul]

variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace w.domain] [BorelSpace w.domain] (μ : AdditiveHaarMeasure F)
  {U : ∀ t, w.Operator σ t} {A : GradedFactor}

/-- Wall regularization with the quotient measure and the chosen grade. -/
def RegularizedGrade (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary)
    (a : w.Continuation σ (p.quotientMeasure μ w)) (hr : 0 < r) (A : GradedFactor)
    (U : ∀ t, w.Operator σ t) : Prop :=
  Wall.Regularizes (P.wallEval (p.wallVector r))
    (fun t => arthur A (t (p.wallVector r)) • a.saturatedValue hu (p.heightAlong hw hr) t) U

/-- The open half-plane of convergence lies in the domain of the saturated continuation. -/
theorem realizes_wall (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary)
    (a : w.Continuation σ (p.quotientMeasure μ w)) (hr : 0 < r) (hx : 0 < (x p.H).re) :
    w.Realizes (p.quotientMeasure μ w) (a.saturatedValue hu (p.heightAlong hw hr) x) := by
  apply a.realizes_saturatedValue
  refine mem_interior_iff_mem_nhds.mpr ?_
  have h : Continuous (fun t : P.ComplexDual => (t p.H).re) :=
    Complex.continuous_re.comp (P.wallEval p.H).continuous
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds hx)] with t ht
  exact p.integrable_weight μ hw ht

/-- At scale one or two a common chamber point is one quarter. -/
theorem operatorLine_of_wall (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary)
    (a : w.Continuation σ (p.quotientMeasure μ w)) (hr : 0 < r) (hr' : r < 4)
    (hx : x p.H = 0) (hU : p.RegularizedGrade μ hw hu a hr A U) :
    p.OperatorLine μ w σ (p.crossing r x)
      (fun z => a.saturatedValue hu (p.heightAlong hw hr) (p.crossing r x z))
      (fun z => pinnedValue A z (U (p.crossing r x z))) A (1 / 4) univ := by
  have hp : ParameterLine (p.crossing r x) := ⟨x, P.wallDirection (p.wallVector r), rfl⟩
  have ht := a.pinned_section hu (p.heightAlong hw hr) (p.crossing_eval hr hx)
    hp.continuous.continuousAt A hU
  have hs : 0 < (p.crossing r x (1 / 4) p.H).re ∧ (p.crossing r x (1 / 4) p.H).re < 1 := by
    rw [p.crossing_parameter hr hx, ← Complex.ofReal_one, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
    constructor <;> linarith
  refine ⟨hp, isPreconnected_univ, mem_univ _, mem_univ _, hs, ?_, ht.2, ht.1⟩
  have h : Continuous (fun z => (p.crossing r x z p.H).re) :=
    Complex.continuous_re.comp ((P.wallEval p.H).continuous.comp hp.continuous)
  filter_upwards [(h.continuousAt.eventually (lt_mem_nhds hs.1)).filter_mono
    nhdsWithin_le_nhds] with z hz
  exact p.realizes_wall μ hw hu a hr hz

open Langlands.LocalFactor Langlands.LocalFactor.Archimedean RootFourier

/-- The real split equation for the pinned value of a regularized grade. -/
theorem real_wall {ι : SL2.G ℝ →ₜ* G} (p : SplitRadical ι P)
    (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : RealCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|)
    (J : w.Continuation σ (p.quotientMeasure (realScaledMeasure c hc) w)) (hx : x p.H = 0)
    (hU : p.RegularizedGrade (realScaledMeasure c hc) hw hu J zero_lt_one
      ((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc) U) :
    p.PreservesJacquet (realScaledCharacter a) (realScaledMeasure c hc) w σ ℓ x
      (pinnedValue ((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc) 0 (U x)) := by
  have hν : ∀ z, p.crossing 1 x z p.H = z := fun z => by
    rw [p.crossing_parameter zero_lt_one hx, Complex.ofReal_one, one_mul]
  have line := p.operatorLine_of_wall _ hw hu J zero_lt_one (by norm_num) hx hU
  rw [← p.crossing_zero 1 x]
  exact p.real_whittaker h hP hw hu hi hℓ d hd b a c hc ha hν line

/-- The complex split equation uses half the diagonal vector as wall coordinate. -/
theorem complex_wall {ι : SL2.G ℂ →ₜ* G} (p : SplitRadical ι P)
    (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : ComplexCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℂˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖)
    (J : w.Continuation σ (p.quotientMeasure (complexScaledMeasure c hc) w)) (hx : x p.H = 0)
    (hU : p.RegularizedGrade (complexScaledMeasure c hc) hw hu J (r := 2) (by norm_num)
      ((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc) U) :
    p.PreservesJacquet (complexScaledCharacter a) (complexScaledMeasure c hc) w σ ℓ x
      (pinnedValue ((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc) 0 (U x)) := by
  have hν : ∀ z, p.crossing 2 x z p.H = 2 * z := fun z => by
    rw [p.crossing_parameter (by norm_num : (0 : ℝ) < 2) hx, Complex.ofReal_ofNat]
  have line := p.operatorLine_of_wall _ hw hu J (by norm_num : (0 : ℝ) < 2) (by norm_num) hx hU
  rw [← p.crossing_zero 2 x]
  exact p.complex_whittaker h hP hw hu hi hℓ d hd b a c hc ha hν line

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
