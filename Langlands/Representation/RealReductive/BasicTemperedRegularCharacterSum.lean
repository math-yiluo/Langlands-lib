import Langlands.Representation.RealReductive.BasicImaginaryTemperedStatement
import Langlands.Representation.RealReductive.CartanFourierCoefficientAnalytic
import Langlands.Representation.RealReductive.DiscreteSeriesRegularCharacterReductionProof
import Langlands.Representation.RealReductive.HasTraceUniqueProof
import Langlands.Representation.RealReductive.HilbertRepresentationIsometry

/-! # The regular character of a finite basic tempered decomposition -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.Analysis MeasureTheory
open scoped BigOperators ContDiff InnerProductSpace Manifold

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Harish-Chandra regularity on `⁰G` gives a regular slice character for an
irreducible Hilbert action that is unitary on `⁰G` and scalar on `A_G`. -/
theorem exists_regularCharacter_of_isUnitaryOnZeroGroup
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, w}) (hR : R.IsInnerType)
    {π : HilbertRepresentation.{v, w} G} (hIrr : π.IsIrreducible)
    (hUnit : IsUnitaryOnZeroGroup R π)
    {χ : R.splitComponent →* ℂˣ} (hχ : Continuous χ)
    (hSplit : HasSplitCharacter R π χ⁻¹) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] :
    ∃ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction (R := R) π χ μ Θ := by
  let S := R.zeroReductive hR
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let : ChartedSpace S.lieAlgebra R.zeroGroup := S.expChartedSpace
  have : LieGroup 𝓘(ℝ, S.lieAlgebra) ∞ R.zeroGroup := S.lieGroup ∞
  have : T2Space R.zeroGroup := S.isEmbedding_complexMatrixRealization.t2Space
  have : SecondCountableTopology
      (Matrix (Fin (Module.finrank ℝ 𝔸)) (Fin (Module.finrank ℝ 𝔸)) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin _ → Fin _ → ℂ))
  have : SecondCountableTopology R.zeroGroup :=
    S.isEmbedding_complexMatrixRealization.secondCountableTopology
  have hSplit' (a : R.splitComponent) (x : π.Space) :
      π.action (a : G) x = (χ a : ℂ)⁻¹ • x := by
    simpa only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val] using hSplit a x
  obtain ⟨⟨hSinner, -, -, -⟩, -, hb, hc, -, -⟩ :=
    compactCentreTraceTransfer.{u, v, w} 𝔸 G R hR χ (Units.continuous_val.comp hχ)
  have hIrr₀ : (π.restrict R.zeroGroup).IsIrreducible := ((hb π hSplit').1).mp hIrr
  have hUnit₀ : (π.restrict R.zeroGroup).IsUnitary := fun g x y => hUnit g x y
  let π₀ : IrreducibleUnitaryHilbertRepresentation.{v, w} R.zeroGroup S.maximalCompact :=
    { Space := π.Space
      action := (π.restrict R.zeroGroup).action
      continuous_action := (π.restrict R.zeroGroup).continuous_action
      unitary := hUnit₀
      irreducible := hIrr₀
      admissible := S.isAdmissible_of_isIrreducible_isUnitary _ hIrr₀ hUnit₀ }
  have htest (f : G → ℂ) (hf : f ∈ TestFunction R χ) :
      (fun g : R.zeroGroup => f g) ∈ manifoldTestFunctions 𝓘(ℝ, S.lieAlgebra) R.zeroGroup := by
    obtain ⟨hs, -, -⟩ := hc ⟨f, hf⟩
    exact ⟨hs, hf.2.1⟩
  obtain ⟨Θ, hΘc, -, hΘt⟩ := hHC S.lieAlgebra S.lieAlgebra 𝓘(ℝ, S.lieAlgebra) R.zeroGroup
    (S.isHarishChandraClass hSinner) S.maximalCompact S.isCompact_maximalCompact
    S.isMaximalCompact.2 μ π₀
  refine ⟨Θ, ?_, fun f hf => (hΘt ⟨_, htest f hf⟩).1, fun f hf => ?_⟩
  · exact hΘc.mono fun g hg =>
      S.isHarishChandraRegular_of_isRegular hSinner ((R.isRegular_zeroReductive_iff hR g).mpr hg)
  · obtain ⟨-, htc, htr⟩ := hΘt ⟨_, htest f hf⟩
    refine ⟨π₀.integratedAction 𝓘(ℝ, S.lieAlgebra) μ ⟨_, htest f hf⟩, htc, htr,
      fun x => ⟨?_, rfl⟩⟩
    have hv : Continuous (fun g : R.zeroGroup => π.action (g : G) x) :=
      π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
    exact ((htest f hf).1.continuous.smul hv).integrable_of_hasCompactSupport
      (htest f hf).2.smul_right

/-- The finite sum of the summands' character functions represents a trace
that is the sum of their traces on every slice test. -/
theorem isRegularCharacterFunction_finsetSum_of_traceSum
    {π : HilbertRepresentation.{v, w} G} {n : ℕ}
    {τ : Fin n → HilbertRepresentation.{v, w} G}
    {χ : R.splitComponent →* ℂˣ} {μ : Measure R.zeroGroup}
    {Θ : Fin n → R.zeroGroup → ℂ}
    (hΘ : ∀ i, IsRegularCharacterFunction (R := R) (τ i) χ μ (Θ i))
    (hTrace : ∀ f : TestFunction R χ, ∃ t : Fin n → ℂ,
      (∀ i, HasTraceOn (τ i).action R.zeroGroup μ f (t i)) ∧
      HasTraceOn π.action R.zeroGroup μ f (∑ i, t i)) :
    IsRegularCharacterFunction (R := R) π χ μ (fun g => ∑ i, Θ i g) := by
  refine ⟨continuousOn_finsetSum Finset.univ (fun i _ => (hΘ i).1), ?_, ?_⟩
  · intro f hf
    simpa only [Finset.mul_sum] using
      (integrable_finsetSum Finset.univ (f := fun i (g : R.zeroGroup) => f (g : G) * Θ i g)
        fun i _ => (hΘ i).2.1 f hf)
  · intro f hf
    obtain ⟨t, ht, hπ⟩ := hTrace ⟨f, hf⟩
    have he (i : Fin n) : t i = ∫ g : R.zeroGroup, f (g : G) * Θ i g ∂μ :=
      hasTraceUnique 𝔸 G R (τ i) R.zeroGroup μ f _ _ (ht i) ((hΘ i).2.2 f hf)
    rw [show (∫ g : R.zeroGroup, f (g : G) * (∑ i, Θ i g) ∂μ) = ∑ i, t i by
      simp only [Finset.mul_sum, integral_finsetSum Finset.univ (fun i _ => (hΘ i).2.1 f hf), he]]
    exact hπ

namespace ParabolicPair

/-- An imaginary noncentral exponent gives an orthogonal decomposition into
irreducible tempered summands whose regular slice characters add to the
character of normalized induction. -/
theorem exists_temperedRegularCharacterSum
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    (hR : R.IsConnectedRealPoints) (hBasic : BasicImaginaryTemperedStatement.{u, v, w} R)
    (hHC : HarishChandraRegularCharacterStatement.{u, u, v, max v w})
    (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual) (hData : P.IsBasicData δ ν)
    (hν : ∀ H : P.splitPart,
      (∀ X : R.lieSplitComponent, traceForm (H : 𝔸) (X.val : 𝔸) = 0) → (ν H).re = 0)
    (χ : R.splitComponent →* ℂˣ) (hχ : Continuous χ) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (hSplit : HasSplitCharacter R (P.normalizedInduction δ ν) χ⁻¹) :
    let π := P.normalizedInduction δ ν
    ∃ (n : ℕ) (τ : Fin n → HilbertRepresentation.{v, max v w} G)
      (e : ∀ i, (τ i).Space →ₗᵢ[ℂ] π.Space) (Θ : Fin n → R.zeroGroup → ℂ),
      (∀ i g x, e i ((τ i).action g x) = π.action g (e i x)) ∧
      (∀ i j, i ≠ j → ∀ x y, ⟪e i x, e j y⟫_ℂ = 0) ∧
      (⨆ i, LinearMap.range (e i).toLinearMap) = ⊤ ∧
      (∀ i, (τ i).IsIrreducible ∧ IsTempered R (τ i) μ ∧ HasSplitCharacter R (τ i) χ⁻¹ ∧
        IsRegularCharacterFunction (R := R) (τ i) χ μ (Θ i)) ∧
      IsRegularCharacterFunction (R := R) π χ μ (fun g => ∑ i, Θ i g) := by
  obtain ⟨-, -, hDecomp⟩ := hBasic hR P δ ν hData hν
  obtain ⟨_ωZ, n, τ, e, -, hConstituents, hOrth, hRange, -, hTrace⟩ := hDecomp
  have hIntertwine (i : Fin n) : ∀ (g : G) (x : (τ i).Space),
      e i ((τ i).action g x) = (P.normalizedInduction δ ν).action g (e i x) :=
    (hConstituents i).2.2.2
  have hTemp i : IsTempered R (τ i) μ := by
    obtain ⟨μ', hμ', hτ'⟩ := (hConstituents i).2.1
    let := hμ'
    exact hτ'.of_isHaarMeasure
  have hSplitτ (i : Fin n) : HasSplitCharacter R (τ i) χ⁻¹ := by
    intro a x
    apply (e i).injective
    rw [hIntertwine, hSplit, map_smul]
  choose Θ hΘ using fun i => exists_regularCharacter_of_isUnitaryOnZeroGroup hHC
    (connectedRealPointsInnerType 𝔸 G R hR) (hConstituents i).1 (hTemp i).1 hχ (hSplitτ i) μ
  exact ⟨n, τ, e, Θ, hIntertwine, hOrth, hRange,
    fun i => ⟨(hConstituents i).1, hTemp i, hSplitτ i, hΘ i⟩,
    isRegularCharacterFunction_finsetSum_of_traceSum hΘ (hTrace χ μ inferInstance)⟩

end ParabolicPair

/-- The Schwartz pairing with the finite character sum is the sum of the
Schwartz pairings with its tempered terms. -/
theorem integral_schwartz_mul_temperedCharacterSum
    (hR : R.IsConnectedRealPoints) (hWeight : TemperedCharacterWeightIntegrableStatement.{u, v, w} R)
    (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    {χ : R.splitComponent →* ℂˣ} {n : ℕ} {τ : Fin n → HilbertRepresentation.{v, w} G}
    {Θ : Fin n → R.zeroGroup → ℂ}
    (h : ∀ i, (τ i).IsIrreducible ∧ IsTempered R (τ i) μ ∧ HasSplitCharacter R (τ i) χ⁻¹ ∧
      IsRegularCharacterFunction (R := R) (τ i) χ μ (Θ i))
    {f : R.zeroGroup → ℂ} (hf : R.schwartzSpace d f) :
    Integrable (fun g => f g * (∑ i, Θ i g)) μ ∧
    (∫ g, f g * (∑ i, Θ i g) ∂μ) = ∑ i, ∫ g, f g * Θ i g ∂μ := by
  have hInt (i : Fin n) :=
    integrable_schwartz_mul_temperedCharacter hR hWeight d μ χ (τ i) (Θ i)
      (h i).1 (h i).2.1 (h i).2.2.1 (h i).2.2.2 hf
  simp only [Finset.mul_sum]
  exact ⟨integrable_finsetSum Finset.univ (fun i _ => hInt i),
    integral_finsetSum Finset.univ (fun i _ => hInt i)⟩

end Langlands.RealReductive
