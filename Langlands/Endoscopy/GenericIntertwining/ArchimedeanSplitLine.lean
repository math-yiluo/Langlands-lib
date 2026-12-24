import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitJacquet
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMinimalInduction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntireLine
import Langlands.Endoscopy.GenericIntertwining.ArthurLine

/-! # Normalizing a single split grade along an affine line -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  MeasureTheory Filter _root_.Topology _root_.InnerProductSpace

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {w : WeylLift P P}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ℓ : σ.Space →L[ℂ] ℂ}
  {F : Type*} [RCLike F] [MeasurableSpace F] [BorelSpace F] {ι : SL2.G F →ₜ* G}
  (p : SplitRadical ι P) (ψ : UnitaryAdditiveCharacter F) (μ : AdditiveHaarMeasure F)

/-- Analytic tests of the two operator families and their defining formulas in
punctured neighborhoods of a chamber point and the specialization point. -/
structure OperatorLine (w : WeylLift P P) [MeasurableSpace w.domain]
    (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : ℂ → P.ComplexDual)
    (J N : ∀ z, w.Operator σ (ν z)) (A : GradedFactor) (s : ℂ) (D : Set ℂ) : Prop where
  affine : ParameterLine ν
  connected : IsPreconnected D
  start : s ∈ D
  zero : 0 ∈ D
  strip : 0 < (ν s p.H).re ∧ (ν s p.H).re < 1
  integral : ∀ᶠ z in 𝓝[≠] s, w.Realizes (p.quotientMeasure μ w) (J z)
  normalized : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f, N z f = (A.inverseArthur z)⁻¹ • J z f
  tests : w.HilbertTests σ ν J N D

variable [MeasurableSpace G] [BorelSpace G]

/-- Nonzero continued integrals on the two models with the literal functional
identity for the normalized operator at the central point. -/
def PreservesJacquet (w : WeylLift P P) (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (ℓ : σ.Space →L[ℂ] ℂ) (x : P.ComplexDual) (N : w.Operator σ x) : Prop :=
  ∃ Ω Ω', EntireJacquet (p.cell μ) (p.character ψ) σ ℓ.toLinearMap Ω ∧
    EntireJacquet (p.cell μ) (p.character ψ) (w.act σ) ℓ.toLinearMap Ω' ∧
    (∀ y, Ω y ≠ 0) ∧ (∀ y, Ω' y ≠ 0) ∧ w.WhittakerEquation σ x N (Ω x) (Ω' (w.parameter x))

/-- The equation applies to any two families with the prescribed integral normalization. -/
theorem PreservesJacquet.equation {p : SplitRadical ι P} {ψ : UnitaryAdditiveCharacter F}
    {μ : AdditiveHaarMeasure F} {x : P.ComplexDual} {N : w.Operator σ x} {Ω Ω'}
    (h : p.PreservesJacquet ψ μ w σ ℓ x N)
    (he : EntireJacquet (p.cell μ) (p.character ψ) σ ℓ.toLinearMap Ω)
    (he' : EntireJacquet (p.cell μ) (p.character ψ) (w.act σ) ℓ.toLinearMap Ω') :
    w.WhittakerEquation σ x N (Ω x) (Ω' (w.parameter x)) := by
  obtain ⟨_, _, h₁, h₂, _, _, e⟩ := h
  rwa [he.unique h₁, he'.unique h₂]

variable [MeasurableSpace w.domain] [BorelSpace w.domain]
  {ν : ℂ → P.ComplexDual} {J N : ∀ z, w.Operator σ (ν z)}
  {A : GradedFactor} {s : ℂ} {D : Set ℂ}

omit [MeasurableSpace F] [BorelSpace F] [MeasurableSpace G] [BorelSpace G] in
private theorem eventually_strip (hp : ParameterLine ν)
    (hs : 0 < (ν s p.H).re ∧ (ν s p.H).re < 1) :
    ∀ᶠ z in 𝓝[≠] s, 0 < (ν z p.H).re ∧ (ν z p.H).re < 1 := by
  have h : Continuous (fun z => (ν z p.H).re) := by
    obtain ⟨x,d,rfl⟩ := hp
    change Continuous (fun z : ℂ => (x p.H + z * d p.H).re)
    fun_prop
  exact (h.continuousAt.eventually (Ioo_mem_nhds hs.1 hs.2)).filter_mono nhdsWithin_le_nhds

private theorem grade_limit (A : GradedFactor) (ha : A.dual.L.denominator 1 = A.L.L.denominator 1) :
    Tendsto ((A.step 1 1 1 one_ne_zero).coefficient * (A.step 1 1 1 one_ne_zero).normalizer)
      (𝓝[≠] 0) (𝓝 1) := by
  have h := (A.step 1 1 1 one_ne_zero).product_limit
  have he : A.dual.value = A.L.value := by
    apply Units.ext
    change (A.dual.L.denominator 1)⁻¹ = (A.L.L.denominator 1)⁻¹
    rw [ha]
  simpa [GradedFactor.ratio_step, GradedFactor.ratio, he] using h

/-- Continue a split coefficient equation across the line and specialize it
using equality of the two reciprocal L-values at one. -/
theorem specialize (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (line : p.OperatorLine μ w σ ν J N A s D)
    (ha : A.dual.L.denominator 1 = A.L.L.denominator 1)
    (coef : ∀ {Ω Ω'}, EntireJacquet (p.cell μ) (p.character ψ) σ ℓ.toLinearMap Ω →
      EntireJacquet (p.cell μ) (p.character ψ) (w.act σ) ℓ.toLinearMap Ω' →
      ∀ (z : ℂ) (hz : 0 < (ν z p.H).re), (ν z p.H).re < 1 →
        ∀ f : P.normalizedInductionSmooth σ (ν z),
          A.gamma z * (Ω' (w.parameter (ν z))).val (p.standardOperator μ hw hz hu f) =
            (Ω (ν z)).val f) :
    p.PreservesJacquet ψ μ w σ ℓ (ν 0) (N 0) := by
  have hu' := w.act_unitary hu
  obtain ⟨Ω, he, hn⟩ := p.exists_family ψ μ h hP (cuspidal_of_minimal hP) hw hu
    (discreteSeries_of_minimal hP hu hi) (smooth_witness (π := σ) P.zeroLevi hℓ)
  obtain ⟨Ω', he', hn'⟩ := p.exists_family ψ μ h hP (cuspidal_of_minimal hP) hw hu'
    (discreteSeries_of_minimal hP hu' (w.act_irreducible hi))
    (smooth_witness (π := w.act σ) P.zeroLevi hℓ)
  let M := A.step 1 1 1 one_ne_zero
  have ch : w.Chamber σ ν J N (fun z => Ω (ν z)) (fun z => Ω' (w.parameter (ν z)))
      M.coefficient M.normalizer s D := by
    refine ⟨line.start, ?_, M.coefficient_meromorphic D, ?_, grade_limit A ha⟩
    · filter_upwards [p.eventually_strip line.affine line.strip, line.integral] with z hz hj f
      rw [w.unique_realizes hj (p.realizes_standard μ hw hz.1 hu)]
      simpa only [M, GradedFactor.coefficient, div_one, Units.val_one, one_mul] using
        coef he he' z hz.1 hz.2 f
    · filter_upwards [line.normalized, M.normalizer_ne] with z hz hne f
      have e : M.normalizer z = A.inverseArthur z := by
        simp only [M, GradedFactor.normalizer, div_one, Units.val_one, one_mul]
      rw [hz, ← e, smul_inv_smul₀ hne]
  let := P.compactSpace_zeroLeviSubgroup hP
  have : FiniteDimensional ℂ σ.Space :=
    Langlands.Archimedean.finiteDimensional_of_compact_unitary_irreducible σ.action Measure.haar
      σ.continuous_action (fun g x => by
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hu g x x, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]) hi
  have : FiniteDimensional ℂ (w.act σ).Space := this
  exact ⟨Ω, Ω', he, he', hn, hn', ch.line_whittaker line.tests line.connected line.zero hu
    (fun _ _ _ => inferInstance) (he.finite_line line.affine hu)
      (he'.finite_line (line.affine.weyl w) hu')⟩

open Langlands.LocalFactor Langlands.LocalFactor.Archimedean RootFourier ArchimedeanFactors

/-- The normalized equation for the real split principal series at the
origin of the radial character parameter. -/
theorem real_whittaker {ι : SL2.G ℝ →ₜ* G} (p : SplitRadical ι P)
    (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : RealCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℝˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) ^ 2 = |(a : ℝ)|)
    (hν : ∀ z, ν z p.H = z)
    (line : p.OperatorLine (realScaledMeasure c hc) w σ ν J N
      ((RealBlocks.singleCharacter d (by simp [hd])).grade a c hc) s D) :
    p.PreservesJacquet (realScaledCharacter a) (realScaledMeasure c hc) w σ ℓ (ν 0) (N 0) := by
  apply p.specialize _ _ h hP hw hu hi hℓ line
  · change (realLFactor [.character d.inverse]).denominator 1 =
      (realLFactor [.character d]).denominator 1
    rw [realLFactor_singleton, realLFactor_singleton]
    change (Complex.Gammaℝ (1 + (-d.exponent + (d.parity.val : ℂ))))⁻¹ =
      (Complex.Gammaℝ (1 + (d.exponent + (d.parity.val : ℂ))))⁻¹
    rw [hd, neg_zero]
  · intro Ω Ω' he he' z hz hz' f
    have e := p.real_coefficient hw hu d (by simp [hd]) b a c hc ha he he' hz hz' f
    have hz₀ : ν z p.H - d.exponent = z := by rw [hν, hd, sub_zero]
    rwa [hz₀] at e

/-- The complex split principal series with the trace character. Inverting
an angular character changes the sign of the weight and preserves its L-factor. -/
theorem complex_whittaker {ι : SL2.G ℂ →ₜ* G} (p : SplitRadical ι P)
    (h : CuspidalJacquetExistence.{u,v,b}) (hP : P.IsMinimal)
    (hw : ι sl2Weyl = w.rep) (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hℓ : ℓ ≠ 0)
    (d : ComplexCharacterData) (hd : d.exponent = 0) (b : SplitCompact ι σ ℓ d.character)
    (a : ℂˣ) (c : NNReal) (hc : 0 < c) (ha : (c : ℝ) = ‖(a : ℂ)‖)
    (hν : ∀ z, ν z p.H = 2 * z)
    (line : p.OperatorLine (complexScaledMeasure c hc) w σ ν J N
      ((ComplexBlocks.singleCharacter d (by simp [hd])).grade a c hc) s D) :
    p.PreservesJacquet (complexScaledCharacter a) (complexScaledMeasure c hc) w σ ℓ (ν 0) (N 0) := by
  apply p.specialize _ _ h hP hw hu hi hℓ line
  · change (complexLFactor [d.inverse]).denominator 1 = (complexLFactor [d]).denominator 1
    rw [complexLFactor_singleton, complexLFactor_singleton]
    change (Complex.Gammaℂ (1 + (-d.exponent + ((-d.weight).natAbs : ℂ) / 2)))⁻¹ =
      (Complex.Gammaℂ (1 + (d.exponent + (d.weight.natAbs : ℂ) / 2)))⁻¹
    rw [hd, neg_zero, Int.natAbs_neg]
  · intro Ω Ω' he he' z hz hz' f
    have e := p.complex_coefficient hw hu d (by simp [hd]) b a c hc ha he he' hz hz' f
    have hz₀ : ν z p.H / 2 - d.exponent = z := by rw [hν, hd]; ring
    rwa [hz₀] at e

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
