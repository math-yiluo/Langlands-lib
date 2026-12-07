import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation

/-! # Positive spherical sections for singleton blocks -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open MeasureTheory Set
open scoped Manifold ContDiff Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {n : ℕ} {i j : Fin n}

/-- The trivial representation realized on constant functions. -/
def constantBlock (F : Type) [RCLike F] (n : ℕ) : Block F n where
  space := Submodule.span ℂ {fun _ => 1}
  smooth := by
    intro f hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    exact contMDiff_const
  translate := by
    intro g f hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  derivative := by
    intro X f hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    have h : rightDerivative (matrixModel F n) X
        (c • (fun _ : Langlands.GeneralLinear n F => (1 : ℂ))) = 0 := by
      funext g
      change rightDerivative (matrixModel F n) X (fun _ => c * 1) g = 0
      simp [rightDerivative, mfderiv_const]
    rw [h]
    exact Submodule.zero_mem _
  moderateGrowth := by
    intro f hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    refine ⟨‖c‖, 0, fun g => ?_⟩
    change ‖c * 1‖ ≤ ‖c‖ * _ ^ 0
    simp

private theorem constantBlock_eval (b : Langlands.GeneralLinear n F)
    (v : (constantBlock F n).KFinite) : v.val b = v.val 1 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp v.2.1
  rw [← hc]
  rfl

private theorem one_mem_constantBlock :
    (fun _ : Langlands.GeneralLinear n F => (1 : ℂ)) ∈ (constantBlock F n).space :=
  Submodule.subset_span rfl

private abbrev constantSingletonBlocks (F : Type) [RCLike F] (n : ℕ) :
    Blocks F (singletons n) :=
  fun _ => constantBlock F 1

/-- The positive spherical section with real normalized exponents, expressed
using logarithmic flat weights and normalized to one on the compact group. -/
def singletonSpherical (t : Fin n → ℝ) (g : Langlands.GeneralLinear n F) : ℝ :=
  Real.exp (∑ k, (t k + blockHalfExponent (singletons n).size k) * borelFlatWeight.L k g)

theorem singletonSpherical_pos (t : Fin n → ℝ) (g : Langlands.GeneralLinear n F) :
    0 < singletonSpherical t g :=
  Real.exp_pos _

private theorem ofReal_singletonSpherical (t : Fin n → ℝ) (g : Langlands.GeneralLinear n F) :
    (singletonSpherical t g : ℂ) =
      borelFlatWeight.toFun (fun k => (t k : ℂ) + blockHalfExponent (singletons n).size k) g := by
  simp only [singletonSpherical, FlatWeight.toFun, Complex.ofReal_exp, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_add]

theorem continuous_singletonSpherical (t : Fin n → ℝ) :
    Continuous (singletonSpherical (F := F) t) := by
  have h' : (fun g : Langlands.GeneralLinear n F =>
      (borelFlatWeight.toFun (fun k => (t k : ℂ) + blockHalfExponent (singletons n).size k) g).re) =
      singletonSpherical (F := F) t := by
    funext g
    rw [← ofReal_singletonSpherical, Complex.ofReal_re]
  rw [← h']
  exact Complex.continuous_re.comp (FlatWeight.smooth_toFun _ _).continuous

theorem singletonSpherical_apply_compact (t : Fin n → ℝ) {k : Langlands.GeneralLinear n F}
    (hk : k ∈ unitaryCompact F n) : singletonSpherical t k = 1 := by
  apply Complex.ofReal_injective
  rw [ofReal_singletonSpherical, FlatWeight.apply_compact _ _ hk, Complex.ofReal_one]

theorem singletonSpherical_mul_compact (t : Fin n → ℝ) (g : Langlands.GeneralLinear n F)
    {k : Langlands.GeneralLinear n F} (hk : k ∈ unitaryCompact F n) :
    singletonSpherical t (g * k) = singletonSpherical t g := by
  apply Complex.ofReal_injective
  rw [ofReal_singletonSpherical, ofReal_singletonSpherical, FlatWeight.apply_mul_compact _ _ _ hk]

theorem singletonSpherical_apply_iwasawa (t : Fin n → ℝ) (u : (singletons n).unipotentSubgroup F)
    (m : (singletons n).Levi F) (k : unitaryCompact F n) :
    (singletonSpherical t (u.val * (singletons n).leviEmbedding F m * k.val) : ℂ) =
      inducingCharacter (singletons n) (fun l => (t l : ℂ)) m := by
  rw [ofReal_singletonSpherical, FlatWeight.toFun_iwasawa]
  rfl

private theorem singletonSpherical_mem_inducedKFinite (t : Fin n → ℝ) :
    (fun g => (singletonSpherical t g : ℂ)) ∈
      inducedKFinite (constantSingletonBlocks F n) (fun k => (t k : ℂ)) := by
  let χ : Fin n → Langlands.GeneralLinear 1 F →* ℂˣ := fun _ => 1
  have hχmem (k : Fin n) : (fun g => (χ k g : ℂ)) ∈ (constantBlock F 1).space :=
    one_mem_constantBlock
  let f (g : Langlands.GeneralLinear n F) := (singletonSpherical t g : ℂ)
  let tρ : Fin n → ℂ := fun k => (t k : ℂ) + blockHalfExponent (singletons n).size k
  have hf : f = borelFlatWeight.toFun tρ := funext (ofReal_singletonSpherical t)
  refine mem_inducedKFinite_of_character_covariance χ hχmem ?_ ⟨?_, ?_⟩ ?_
  · change ContMDiff (matrixModel F n) 𝓘(ℝ, ℂ) ∞ f
    rw [hf]
    exact FlatWeight.smooth_toFun _ _
  · intro u hu g
    change f (u * g) = f g
    rw [hf, FlatWeight.apply_mul_left_unipotent _ _ hu]
  · intro m g
    change f ((singletons n).leviEmbedding F m * g) = _ * f g
    rw [hf, FlatWeight.apply_mul_left_levi, characterInducingMultiplier]
    simp [χ, tρ, FlatSection.leviPower, inducingCharacter]
  · change f ∈ _
    rw [mem_kFiniteVectors_iff]
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {f})
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hk : Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k.val f = f := by
      funext g
      exact congrArg Complex.ofReal (singletonSpherical_mul_compact t g k.2)
    change Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) k.val f ∈ _
    rw [hk]
    exact Submodule.subset_span rfl

section Adjacent

variable [MeasurableSpace F]

/-- The spherical integral converges and is a positive scalar multiple of the
spherical section with the permuted parameters. -/
def IsSingletonSphericalIntegral (μ : AdditiveHaarMeasure F) (σ : Equiv.Perm (Fin n))
    (t : Fin n → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ g : Langlands.GeneralLinear n F,
    let f := fun x : InversionCoordinates (singletons n) σ → F =>
      singletonSpherical t (((weylRepresentative F (singletons n) σ)⁻¹ *
        inversionRadical F (singletons n) σ x) * g)
    Integrable f (Measure.pi fun _ => μ.measure) ∧
      (∫ x, f x ∂(Measure.pi fun _ => μ.measure)) = c * singletonSpherical (fun k => t (σ⁻¹ k)) g

private theorem integral_singletonSpherical_adjacent_of_intertwiningIntegral
    (μ : AdditiveHaarMeasure F) (t : Fin n → ℝ)
    {A : InducedMap (constantSingletonBlocks F n) (fun k => (t k : ℂ))
      (permutedBlocks (adjacentPerm i j) (constantSingletonBlocks F n))
      (permutedParameter (adjacentPerm i j) (fun k => (t k : ℂ)))}
    (hA : IsIntertwiningIntegral μ (adjacentPerm i j) (constantSingletonBlocks F n)
      (fun k => (t k : ℂ)) A) :
    IsSingletonSphericalIntegral μ (adjacentPerm i j) t := by
  let S : inducedKFinite (constantSingletonBlocks F n) (fun k => (t k : ℂ)) :=
    ⟨_, singletonSpherical_mem_inducedKFinite t⟩
  let T := A.1 S
  let t' : Fin n → ℝ := fun k => t ((adjacentPerm i j)⁻¹ k)
  have hTK (k : Langlands.GeneralLinear n F) (hk : k ∈ unitaryCompact F n) :
      T.val k = T.val 1 := by
    rw [← (hA S k).2, ← (hA S 1).2]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [mul_one]
      exact congrArg Complex.ofReal (singletonSpherical_mul_compact t _ hk)
  have hT (g : Langlands.GeneralLinear n F) : T.val g = T.val 1 * (singletonSpherical t' g : ℂ) := by
    obtain ⟨u, m, k, rfl⟩ := exists_unipotent_mul_levi_mul_compact (B := singletons n) g
    have hU (x : Langlands.GeneralLinear n F) : T.val (u.val * x) = T.val x :=
      (T.2.1.2 []).1 _ u.2 x
    have hcov := inducedKFinite_character_covariance (B := singletons n)
      (π := constantSingletonBlocks F n) (s := fun l => (t' l : ℂ))
      (fun _ => 1) (fun _ v g => by simpa using constantBlock_eval g v) T m k.val
    rw [singletonSpherical_apply_iwasawa, mul_assoc, hU, hcov, hTK k.val k.2,
      characterInducingMultiplier]
    simpa using mul_comm (inducingCharacter (singletons n) (fun l => (t' l : ℂ)) m) (T.val 1)
  have hval (g : Langlands.GeneralLinear n F) :
      ∫ x : InversionCoordinates (singletons n) (adjacentPerm i j) → F,
          singletonSpherical t (((weylRepresentative F (singletons n) (adjacentPerm i j))⁻¹ *
            inversionRadical F (singletons n) (adjacentPerm i j) x) * g)
            ∂(Measure.pi fun _ => μ.measure) = (T.val g).re := by
    rw [← (hA S g).2]
    exact integral_re (hA S g).1
  have hI (g : Langlands.GeneralLinear n F) :
      Integrable (fun x : InversionCoordinates (singletons n) (adjacentPerm i j) → F =>
        singletonSpherical t (((weylRepresentative F (singletons n) (adjacentPerm i j))⁻¹ *
          inversionRadical F (singletons n) (adjacentPerm i j) x) * g))
        (Measure.pi fun _ => μ.measure) := by
    simpa only [S, Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re] using
      Complex.reCLM.integrable_comp (hA S g).1
  refine ⟨(T.val 1).re, ?_, fun g => ⟨hI g, ?_⟩⟩
  · rw [← hval 1]
    let M : Measure (InversionCoordinates (singletons n) (adjacentPerm i j) → F) :=
      Measure.pi fun _ => μ.measure
    apply (integral_pos_iff_support_of_nonneg (μ := M)
      (fun x => (singletonSpherical_pos t _).le) (hI 1)).mpr
    have hsupport : Function.support (fun x : InversionCoordinates (singletons n) (adjacentPerm i j) → F =>
        singletonSpherical t (((weylRepresentative F (singletons n) (adjacentPerm i j))⁻¹ *
          inversionRadical F (singletons n) (adjacentPerm i j) x) * 1)) = Set.univ := by
      ext x
      simp [(singletonSpherical_pos t _).ne']
    rw [hsupport, show M = Measure.pi (fun _ => μ.measure) from rfl, Measure.pi_univ]
    exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun _ _ =>
      isOpen_univ.measure_ne_zero μ.measure univ_nonempty)
  · dsimp only
    rw [hval g, hT g, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, t']

private def realTrivialCharacterData : RealCharacterData where
  character := 1
  parity := 0
  exponent := 0
  character_eq := by intro x; simp

private def complexTrivialCharacterData : ComplexCharacterData where
  character := 1
  weight := 0
  exponent := 0
  character_eq := by intro x; simp

theorem isSingletonSphericalIntegral_adjacent_real (hij : j.val = i.val + 1)
    (μ : AdditiveHaarMeasure ℝ) (t : Fin n → ℝ) (ht : 0 < t i - t j) :
    IsSingletonSphericalIntegral μ (adjacentPerm i j) t := by
  let d : Fin n → RealCharacterData := fun _ => realTrivialCharacterData
  have hχ (k : Fin n) (g : Langlands.GeneralLinear 1 ℝ) : (realSingletonChar d k g : ℂ) = 1 := by
    simp [realSingletonChar, d, realTrivialCharacterData]
  have hcov (k : Fin n) (v : (constantBlock ℝ 1).KFinite) g :
      v.val g = (realSingletonChar d k g : ℂ) * v.val 1 := by
    rw [hχ, one_mul, constantBlock_eval]
  have hmem (k : Fin n) : (fun g => (realSingletonChar d k g : ℂ)) ∈ (constantBlock ℝ 1).space := by
    simp_rw [hχ]
    exact one_mem_constantBlock
  have ht' : 0 < ((t i : ℂ) - (t j : ℂ) + (d i).exponent - (d j).exponent).re := by
    simpa [d, realTrivialCharacterData] using ht
  obtain ⟨A, hA⟩ := exists_adjacentIntertwining (s := fun k => (t k : ℂ))
    hij (realSingletonChar d) hcov hmem μ
    (real_integral_comp_mul μ) fun f g => real_adjacent_dominated d hcov hij μ ht' f g
  exact integral_singletonSpherical_adjacent_of_intertwiningIntegral μ t hA

theorem isSingletonSphericalIntegral_adjacent_complex (hij : j.val = i.val + 1)
    (μ : AdditiveHaarMeasure ℂ) (t : Fin n → ℝ) (ht : 0 < t i - t j) :
    IsSingletonSphericalIntegral μ (adjacentPerm i j) t := by
  let d : Fin n → ComplexCharacterData := fun _ => complexTrivialCharacterData
  have hχ (k : Fin n) (g : Langlands.GeneralLinear 1 ℂ) : (complexSingletonChar d k g : ℂ) = 1 := by
    simp [complexSingletonChar, d, complexTrivialCharacterData]
  have hcov (k : Fin n) (v : (constantBlock ℂ 1).KFinite) g :
      v.val g = (complexSingletonChar d k g : ℂ) * v.val 1 := by
    rw [hχ, one_mul, constantBlock_eval]
  have hmem (k : Fin n) : (fun g => (complexSingletonChar d k g : ℂ)) ∈ (constantBlock ℂ 1).space := by
    simp_rw [hχ]
    exact one_mem_constantBlock
  have ht' : 0 < ((t i : ℂ) - (t j : ℂ) + (d i).exponent - (d j).exponent).re := by
    simpa [d, complexTrivialCharacterData] using ht
  obtain ⟨A, hA⟩ := exists_adjacentIntertwining (s := fun k => (t k : ℂ))
    hij (complexSingletonChar d) hcov hmem μ
    (complex_integral_comp_mul μ) fun f g => complex_adjacent_dominated d hcov hij μ ht' f g
  exact integral_singletonSpherical_adjacent_of_intertwiningIntegral μ t hA

end Adjacent

end Langlands.NormalizedIntertwining.Archimedean
