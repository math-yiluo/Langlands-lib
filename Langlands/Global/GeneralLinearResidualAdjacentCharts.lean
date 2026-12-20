import Langlands.Global.GeneralLinearResidualRankOneCharts
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonAdjacentIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviLanding
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactPictureIndependence
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesMeromorphicComposition

/-! # Strip estimates for adjacent archimedean intertwiners -/
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Langlands.ComplexAnalysis BlockShape MeasureTheory Set RealSwapLandingRankOne
open ComplexUnitary (chartCompact swapRadial)
open ComplexRankOneChart (negateUnitary weightParity weightParity_sign)
open scoped Manifold ContDiff Matrix.Norms.Operator NNReal
open private compactRestriction_eval_character from
  Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesMeromorphicComposition
open private adjacentSwapIntegrand_integral blockU_negateUnitary_toUnits from
  Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonAdjacentIntegral
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {n : ℕ} {B : BlockShape n} {π : Blocks F B}

/-- The common parameter on all inversions of a permutation. -/
def IsCommonInversionLine {b : ℕ} (σ : Equiv.Perm (Fin b)) (s : ℂ → Fin b → ℂ) : Prop :=
  ∀ z, ∀ ij ∈ permutationInversions b σ, s z ij.1 - s z ij.2 = z

/-- Transport to and from the induced modules at zero. -/
def MeromorphicFamily.flatValue {C : BlockShape n} {ρ : Blocks F C}
    {θ : (Fin B.length → ℂ) → Fin C.length → ℂ} (P : MeromorphicFamily π ρ id θ)
    (t : Fin B.length → ℂ) : inducedKFinite π 0 →ₗ[ℂ] inducedKFinite ρ 0 :=
  flatTransport (compactPictureParameterIndependenceFor F) ρ (θ t) 0 ∘ₗ
    (P.value t).val ∘ₗ flatTransport (compactPictureParameterIndependenceFor F) π 0 t

/-- Growth in the common inversion parameter on every compact evaluation. -/
def HasInversionLineGrowth (σ : Equiv.Perm (Fin B.length)) (π : Blocks F B)
    (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)) : Prop :=
  ∀ s, IsCommonInversionLine σ s → ∀ (f : inducedKFinite π 0) k m,
    HasStripQuotientExtension (fun z => compactRestriction (P.flatValue (s z) f) k m)

variable {i j : Fin n}

private theorem adjacent_growth_of_integral [MeasurableSpace F] {μ : AdditiveHaarMeasure F}
    {π : Blocks F (singletons n)} (hij : j.val = i.val + 1)
    (χ : Fin n → Langlands.GeneralLinear 1 F →* ℂˣ)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (χ a g : ℂ) * v.val 1)
    {P : MeromorphicFamily π (permutedBlocks (Equiv.swap i j) π) id
      (permutedParameter (Equiv.swap i j))}
    (hP : IsUnnormalizedPresentation μ (Equiv.swap i j) π P)
    (h : ∀ (s : ℂ → Fin n → ℂ), (∀ z, s z i - s z j = z) →
      ∀ (f : ∀ t : Fin n → ℂ, inducedKFinite π t),
      (∀ t (k : unitaryCompact F n), (f t).val k.val = (f 0).val k.val) →
      ∀ k : Matrix.unitaryGroup (Fin n) F, HasStripQuotientExtension (fun z =>
        ∫ x, adjacentSwapIntegrand F i j (f (s z)).val (Unitary.toUnits k) x
          ∂(Measure.pi fun _ => μ.measure))) : HasInversionLineGrowth (Equiv.swap i j) π P := by
  intro s hs v k m
  let f := fun t => flatTransport (compactPictureParameterIndependenceFor F) π 0 t v
  have hf (t) (k : unitaryCompact F n) : (f t).val k.val = (f 0).val k.val := by
    simp only [f, apply_eq_compactRestriction_one, compactRestriction_flatTransport]
  have hp (z) : s z i - s z j = z := hs z (i,j) (by
    rw [permutationInversions_adjacentSwap hij.symm]; exact Finset.mem_singleton_self _)
  let ξ := fun a => χ ((Equiv.swap i j)⁻¹ a)
  obtain ⟨A, hA⟩ := hP
  refine ((HasStripQuotientExtension.const (∏ a, (ξ a (m a) : ℂ))).mul
    (h s hp f hf (compactToUnitary k))).congr A (fun z hz => ?_)
  have hcone : ∀ ab ∈ permutationInversions (singletons n).length (Equiv.swap i j),
      A < (s z ab.1 - s z ab.2).re := fun ab hab => by rw [hs z ab hab]; exact hz
  have he := ((hA (s z) hcone).2 (f (s z)) k.val).2
  rw [toUnits_compactToUnitary, compactRestriction_eval_character ξ
    (fun a => hχ ((Equiv.swap i j)⁻¹ a))]
  simp only [MeromorphicFamily.flatValue, LinearMap.comp_apply, compactRestriction_flatTransport]
  exact congrArg ((∏ a, (ξ a (m a) : ℂ)) * ·)
    (he.trans (apply_eq_compactRestriction_one _ k))

theorem real_adjacent_inversionLineGrowth {μ : AdditiveHaarMeasure ℝ}
    {π : Blocks ℝ (singletons n)} (hπ : ∀ a, (π a).IsIrreducibleAdmissible)
    (hij : j.val = i.val + 1)
    {P : MeromorphicFamily π (permutedBlocks (Equiv.swap i j) π) id
      (permutedParameter (Equiv.swap i j))}
    (hP : IsUnnormalizedPresentation μ (Equiv.swap i j) π P) :
    HasInversionLineGrowth (Equiv.swap i j) π P := by
  choose d _ hd using fun a => exists_realCharacterData_of_block (π a) (hπ a)
  apply adjacent_growth_of_integral hij (realSingletonChar d) hd hP
  intro s hs f hflat k
  have hp : (i : ℕ) + 1 < n := by omega
  obtain ⟨D, hD⟩ := RealBlockFourierFinite.exists_trigPoly_of_mem_kFiniteVectors hp
    (f 0).2.1.1.continuous (f 0).2.2
  let g := Unitary.toUnits k
  let φ := fun θ => (f 0).val (blockRotation n i θ * g)
  have hφ : φ ∈ RealBlockFourierFinite.trigPoly D := hD g k.2
  let b := (d i).exponent - (d j).exponent
  let c := Measure.addHaarScalarFactor μ.measure (volume : Measure ℝ)
  refine ((HasStripQuotientExtension.const (c : ℂ)).mul
    ((RealRankOneFourier.angleTransformAtZero_extension hφ).translate b)).congr (-b.re) (fun z hz => ?_)
  have hu : 0 < (z + b).re := by rw [Complex.add_re]; linarith
  have hφz (θ : ℝ) : (f (s z)).val (blockRotation n i θ * g) = φ θ :=
    hflat (s z) ⟨_, (unitaryCompact ℝ n).mul_mem (blockRotation_mem_unitaryCompact n i θ) k.2⟩
  have he : s z i - s z j + (d i).exponent - (d j).exponent = z + b := by
    rw [hs, add_sub_assoc]
  obtain ⟨_, _, h⟩ := RealRankOneFourier.exists_differentiable_trigPolyIntegral hφ
  have hi := (h (z + b) hu).1
  have ht : IntegrableOn (fun θ : ℝ => (Real.sin θ : ℂ) ^ (z + b - 1) *
      (f (s z)).val (blockRotation n i θ * g)) (Ioo 0 Real.pi) := by
    simp_rw [hφz]; exact hi
  have hx := (real_adjacentSwapIntegral_eq_angleIntegral hij μ (f (s z)).val g (z + b)
    (fun θ hθ => by rw [eval_adjacentSignedChart_real d hd hij _ _ (sin_pos_of_mem_Ioo hθ), he]) ht).2
  simp_rw [hφz] at hx
  exact hx.symm

theorem complex_adjacent_inversionLineGrowth {μ : AdditiveHaarMeasure ℂ}
    {π : Blocks ℂ (singletons n)} (hπ : ∀ a, (π a).IsIrreducibleAdmissible)
    (hij : j.val = i.val + 1)
    {P : MeromorphicFamily π (permutedBlocks (Equiv.swap i j) π) id
      (permutedParameter (Equiv.swap i j))}
    (hP : IsUnnormalizedPresentation μ (Equiv.swap i j) π P) :
    HasInversionLineGrowth (Equiv.swap i j) π P := by
  choose d _ hd using fun a => exists_complexCharacterData_of_block (π a) (hπ a)
  have hχ : ∀ a (v : (π a).KFinite) g, v.val g = (complexSingletonChar d a g : ℂ) * v.val 1 := hd
  apply adjacent_growth_of_integral hij (complexSingletonChar d) hχ hP
  intro s hs f hflat k
  let g := Unitary.toUnits k
  have hp : (i : ℕ) + 2 ≤ n := by omega
  have hne : i ≠ j := by omega
  let w := inducedRep π 0 k (f 0)
  let φ := ComplexBlock.restrictLin i hp w.val
  have hcont : Continuous φ := (ComplexBlock.contMDiff_restrictLin i hp w.2.1.1).continuous
  have hfin := ComplexBlock.restrictLin_mem_kFiniteVectors i hp w.2.2
  obtain ⟨Q, hQ⟩ := UnitaryFinitePolynomial.exists_mvPolynomial_of_mem_kFiniteVectors hcont hfin 1
  simp only [one_mul] at hQ
  have hφ (x : Matrix.unitaryGroup (Fin 2) ℂ) :
      φ (Unitary.toUnits x) = (f 0).val (Unitary.toUnits (ComplexBlock.blockU i hp x) * g) := by
    change w.val (ComplexBlock.block i hp (Unitary.toUnits x)) = _
    rw [ComplexBlock.block_toUnits]; rfl
  let parity := weightParity (d i) (d j)
  have hsign (z : ℂ) :
      MvPolynomial.eval (UnitaryFinitePolynomial.coordValue (negateUnitary (chartCompact z))) Q =
        (-1 : ℂ) ^ parity *
          MvPolynomial.eval (UnitaryFinitePolynomial.coordValue (chartCompact z)) Q := by
    rw [← hQ, ← hQ, hφ, hφ, blockU_negateUnitary_toUnits hij hp, mul_assoc,
      inducedKFinite_apply_diagonalUnits (complexSingletonChar d) hχ,
      complex_adjacentDiagonal_neg_character d 0 hne, weightParity_sign]
  let c := Measure.addHaarScalarFactor μ.measure (volume : Measure ℂ)
  let b := (d i).exponent - (d j).exponent
  have hpar := ComplexRankOneChart.weightParity_lt_two (d i) (d j)
  refine ((HasStripQuotientExtension.const (c : ℂ)).mul
    ((ComplexRankOneChart.polynomialTransform_extension Q parity hpar hsign).translate b)).congr
    (-b.re) (fun u hu => ?_)
  let V := fun z : ℂ => (f (s u)).val (adjacentSignedChart ℂ i j hne z * g)
  have heval (z : ℂ) : V z = swapRadial (u + b) z *
      MvPolynomial.eval (UnitaryFinitePolynomial.coordValue (chartCompact z)) Q := by
    have hk : Unitary.toUnits (ComplexBlock.blockU i hp (chartCompact z)) * g ∈ unitaryCompact ℂ n :=
      (unitaryCompact ℂ n).mul_mem (ComplexBlock.blockU i hp (chartCompact z)).2 k.2
    have he := hflat (s u) ⟨_, hk⟩
    change (f (s u)).val (Unitary.toUnits (ComplexBlock.blockU i hp (chartCompact z)) * g) = _ at he
    dsimp only [V]
    rw [eval_adjacentSignedChart_complex d hχ hij hp, he, ← hQ, hφ, hs, add_sub_assoc]
  obtain ⟨_, _, h⟩ := ComplexRankOneChart.exists_differentiable_compactChartIntegral_of_polynomial
    Q parity hpar hsign
  have hi := (h (u + b) (by rw [Complex.add_re]; linarith)).1
  have hμ : μ.measure = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  have hV : Integrable V μ.measure := by
    rw [hμ]; apply Integrable.smul_measure_nnreal; simp_rw [show V = _ from funext heval]; exact hi
  have hx := (adjacentSwapIntegrand_integral hij μ.measure (f (s u)).val g hV).2
  rw [hμ, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul] at hx
  rw [hμ, hx, ComplexRankOneChart.polynomialTransform]
  simp_rw [← heval]
  rfl

end Langlands.NormalizedIntertwining.Archimedean
