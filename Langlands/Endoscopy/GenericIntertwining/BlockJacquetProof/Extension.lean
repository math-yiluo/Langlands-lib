import Langlands.Endoscopy.GenericIntertwining.BlockJacquetProof.Integral
import Langlands.Representation.Jacquet.CharacterAveraging
import Langlands.Representation.RankinSelberg.TwoBlockDeformationAnalytic
import Langlands.Representation.Twist.ContinuousCharacterProof

/-! # Extension of the block Jacquet integral to a Whittaker functional -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.BlockModels

open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized
open MeasureTheory HarmonicAnalysis Whittaker Plancherel Jacquet.Localization

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] fieldTopology fieldValuativeRel fieldLocal fieldTopologicalRing fieldT2
  glLocallyCompact glNonarchimedean

/-- The standard Whittaker character has open kernel. -/
theorem isOpen_ker_entrywiseCharacter (ψ : UnitaryAdditiveCharacter F.Carrier) (N : ℕ) :
    IsOpen ((entrywiseCharacter ψ.complex N).ker : Set (upperUnipotent N F.Carrier)) := by
  rcases N with _ | n
  · have h : ((entrywiseCharacter ψ.complex 0).ker : Set (upperUnipotent 0 F.Carrier)) =
        Set.univ := by
      ext g
      have hg : g = 1 := Subtype.ext (Units.ext (Matrix.ext fun i => Fin.elim0 i))
      simp [hg]
    rw [h]
    exact isOpen_univ
  · have := F.canonicalTopologicalData.upperUnipotentNonarchimedean (n + 1)
    rw [entrywiseCharacter_eq_standardCharacter]
    exact isOpen_ker_of_continuous_complex_character _ (standardCharacterContinuous ψ n).continuous

variable {N : ℕ} (B : BlockShape N) (π : Blocks.{u, v} F.canonicalTopologicalData B)
variable [MeasurableSpace (GeneralLinear N F.Carrier)] [BorelSpace (GeneralLinear N F.Carrier)]
  [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] (μ : Measure F.Carrier)
  [μ.IsAddHaarMeasure] (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ω : Module.Dual ℂ (BlockTensor F.canonicalTopologicalData B π)) (s : Fin B.length → ℂ)

/-- The Jacquet integrand at the parameter `s`. -/
abbrev cellIntegrand (f : (standard F B).sections (leviAction F B π s)) :
    (jacquetCell F B μ).domain → ℂ :=
  (jacquetCell F B μ).integrand (entrywiseCharacter ψ.complex N) (standard F B)
    (leviAction F B π s) ω f

theorem cellIntegrand_add (f g : (standard F B).sections (leviAction F B π s)) :
    cellIntegrand F B π μ ψ ω s (f + g) =
      cellIntegrand F B π μ ψ ω s f + cellIntegrand F B π μ ψ ω s g := by
  funext n
  change ω ((standard F B).eval (leviAction F B π s) f ((long F B)⁻¹ * n.val) +
      (standard F B).eval (leviAction F B π s) g ((long F B)⁻¹ * n.val)) * _ = _
  rw [map_add, add_mul]
  rfl

theorem cellIntegrand_smul (c : ℂ) (f : (standard F B).sections (leviAction F B π s)) :
    cellIntegrand F B π μ ψ ω s (c • f) = c • cellIntegrand F B π μ ψ ω s f := by
  funext n
  change ω (c • (standard F B).eval (leviAction F B π s) f ((long F B)⁻¹ * n.val)) * _ = _
  rw [map_smul, smul_eq_mul, mul_assoc]
  rfl

theorem cellIntegrand_zero :
    cellIntegrand F B π μ ψ ω s 0 = 0 := by
  have h := cellIntegrand_smul F B π μ ψ ω s 0 0
  rw [zero_smul, zero_smul] at h
  exact h

/-- Sections whose Jacquet integrand is integrable. -/
def integrableSections : Submodule ℂ ((standard F B).sections (leviAction F B π s)) where
  carrier := {f | Integrable (cellIntegrand F B π μ ψ ω s f) (jacquetCell F B μ).μ}
  add_mem' {f g} hf hg := by
    change Integrable (cellIntegrand F B π μ ψ ω s (f + g)) (jacquetCell F B μ).μ
    rw [cellIntegrand_add]
    exact hf.add hg
  zero_mem' := by
    change Integrable (cellIntegrand F B π μ ψ ω s 0) (jacquetCell F B μ).μ
    rw [cellIntegrand_zero]
    exact integrable_zero _ _ _
  smul_mem' c f hf := by
    change Integrable (cellIntegrand F B π μ ψ ω s (c • f)) (jacquetCell F B μ).μ
    rw [cellIntegrand_smul]
    exact hf.smul c

/-- The Jacquet integral on the integrable sections. -/
def cellIntegral : integrableSections F B π μ ψ ω s →ₗ[ℂ] ℂ where
  toFun f := ∫ n, cellIntegrand F B π μ ψ ω s f.val n ∂(jacquetCell F B μ).μ
  map_add' f g := by
    change ∫ n, cellIntegrand F B π μ ψ ω s (f.val + g.val) n ∂(jacquetCell F B μ).μ = _
    rw [cellIntegrand_add]
    exact integral_add f.property g.property
  map_smul' c f := by
    change ∫ n, cellIntegrand F B π μ ψ ω s (c • f.val) n ∂(jacquetCell F B μ).μ = _
    rw [cellIntegrand_smul]
    exact integral_smul c _

variable {ω}

/-- At every parameter the Jacquet integral, on the sections where it converges
absolutely, is the restriction of a Whittaker functional. -/
theorem exists_jacquetFunctional
    (hω : ω ∈ functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex)
      (leviTensor F.canonicalTopologicalData B π 0).representation) :
    ∃ J : functionals (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)
        ((standard F B).ind (leviAction F B π s)),
      ∀ f : (standard F B).sections (leviAction F B π s),
        Integrable (cellIntegrand F B π μ ψ ω s f) (jacquetCell F B μ).μ →
          J.val f = ∫ n, cellIntegrand F B π μ ψ ω s f n ∂(jacquetCell F B μ).μ := by
  let V' := integrableSections F B π μ ψ ω s
  have hV' : ∀ (u : upperUnipotent N F.Carrier) (f : (standard F B).sections
      (leviAction F B π s)), f ∈ V' → (standard F B).ind (leviAction F B π s) u f ∈ V' :=
    fun u f hf => (hasIntegral_ind F B π μ ψ ω hω s ⟨hf, rfl⟩ u).1
  let J' := cellIntegral F B π μ ψ ω s
  have hJ' : ∀ (u : upperUnipotent N F.Carrier) (f : V'),
      J' ⟨(standard F B).ind (leviAction F B π s) u f, hV' u f f.property⟩ =
        (entrywiseCharacter ψ.complex N u : ℂ) * J' f :=
    fun u f => (hasIntegral_ind F B π μ ψ ω hω s ⟨f.property, rfl⟩ u).2
  have hρ : IsSmooth ((standard F B).ind (leviAction F B π s)) :=
    Induction.smoothInduced_smooth _ _
  have hχ := isOpen_ker_entrywiseCharacter F ψ N
  obtain ⟨J, hJ⟩ := exists_functional_extension V' J' fun f hf hr =>
    apply_eq_zero_of_mem_relations hρ hχ (RankinSelberg.TwoBlockDeformation.unipotentExhaustion F N)
      (RankinSelberg.TwoBlockDeformation.isCompact_unipotentExhaustion F N)
      (RankinSelberg.TwoBlockDeformation.monotone_unipotentExhaustion F N)
      (RankinSelberg.TwoBlockDeformation.exists_mem_unipotentExhaustion F N) V' hV' J' hJ' hf hr
  exact ⟨J, fun f hf => hJ ⟨f, hf⟩⟩

end Langlands.Endoscopy.GenericIntertwining.BlockModels
