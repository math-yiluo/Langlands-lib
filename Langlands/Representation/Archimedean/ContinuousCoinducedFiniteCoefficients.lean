import Langlands.Representation.Archimedean.ContinuousCoinducedCoefficientBound
import Langlands.Representation.Archimedean.ContinuousCoinducedCompactFinite

/-! # Coefficients of compact-finite vectors in the induced Hilbert space -/

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Archimedean

open ContRepresentation
open Langlands.HarishChandraSchwartz Langlands.QuotientIntegration Langlands.FiniteVectors
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal InnerProductSpace

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {P K : Subgroup G} [LocallyCompactSpace P] [MeasurableSpace P] [BorelSpace P]
  [CompactSpace K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : ContRepresentation ℂ P V)
  (hPK : IsIwasawaPair P K) (hP : IsClosed (P : Set G))
  (hπ : Continuous fun x : P × V => π x.1 x.2)
  (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
  (μP : Measure P) [μP.IsHaarMeasure]
  (b : C(G, ℝ≥0)) (hb : HasCompactSupport b)
  (hnorm : IsNormalizingFunction P μP.inv fun x => (b x : ℝ≥0∞))
  (hmod : ∀ (p : P) (v : V), ‖π p v‖ ^ 2 = (modularCharacter p : ℝ) * ‖v‖ ^ 2)

local notation "A" => π.coind (subgroupSubtypeHom P)
local notation "J" => coinducedHilbertEmbedding π b hb μG μP hnorm hmod
local notation "β" => coinducedHilbertAction π b hb μG μP hnorm hmod
local notation "βK" => (β).comp K.subtype
local notation "H" => InvariantPositiveForm.HilbertCompletion
  (coinducedInvariantPositiveForm π b hb μG μP hnorm hmod)

set_option maxHeartbeats 400000 in
include hPK hP hπ in
/-- Every compact-finite vector of the induced Hilbert realization is represented by a
continuous section when the inducing space is finite-dimensional. -/
theorem mem_range_coinducedHilbertEmbedding_of_isFiniteVector [FiniteDimensional ℂ V] (x : H)
    (hx : IsFiniteVector (linearRepresentation βK) x) :
    x ∈ Set.range J := by
  have hsurj : Function.Surjective fun a : P × K => a.1.val * a.2.val := by
    rintro g
    obtain ⟨p, hp, k, hk, rfl⟩ := hPK g
    exact ⟨(⟨p, hp⟩, ⟨k, hk⟩), rfl⟩
  let τ : ContRepresentation ℂ (P ⊓ K : Subgroup G) V :=
    π.restrict (Subgroup.inclusion inf_le_left)
  let φ : (P ⊓ K : Subgroup G) →ₜ* K := subgroupInclusionHom inf_le_right
  let R := coindRestrictCompactEquiv (σ := τ) (fun _ => rfl) hsurj hP
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)) hπ
  let Jc : τ.coindV φ →L[ℂ] H := (J).comp R.symm.toContinuousLinearMap
  have hact (k : K) (s : τ.coindV φ) :
      Jc (τ.coind φ k s) = βK k (Jc s) := by
    change J (R.symm (τ.coind φ k s)) = β k.val (J (R.symm s))
    rw [coinducedHilbertAction_embedding]
    exact congrArg J (congrArg (fun T : τ.coindV φ →L[ℂ] π.coindV (subgroupSubtypeHom P) =>
      T s) (R.symm.isIntertwining k))
  have hβ : IsContinuousRepresentation βK := by
    change Continuous (fun x : K × H => β x.1.val x.2)
    have hi : Continuous (fun x : K × H => (x.1.val, x.2)) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    have hh : Continuous (fun x : G × H => β x.1 x.2) :=
      isContinuousRepresentation_coinducedHilbertAction π b hb μG μP hnorm hmod
    exact Continuous.comp (g := fun x : G × H => β x.1 x.2)
      (f := fun x : K × H => (x.1.val, x.2)) hh hi
  have hJc : Function.Injective Jc :=
    (coinducedHilbertEmbedding_injective π b hb μG μP hnorm hmod).comp R.symm.injective
  have hdense : DenseRange Jc :=
    (coinducedHilbertEmbedding_denseRange π b hb μG μP hnorm hmod).comp
      R.symm.surjective.denseRange (J).continuous
  let E := compactCoinducedFiniteEquiv τ φ βK hβ Jc hact hJc hdense
  obtain ⟨f, hf⟩ := E.surjective ⟨x, hx⟩
  exact ⟨R.symm f.val, congrArg Subtype.val hf⟩

/-- If the spherical majorant belongs to `Lᵖ`, all matrix coefficients
of pairs of compact-finite vectors of the normalized induction belong to `Lᵖ`. -/
def CoinducedHilbertFiniteCoefficientStatement [FiniteDimensional ℂ V] : Prop :=
  IsClosed (P : Set G) → (Continuous fun x : P × V => π x.1 x.2) →
    ∀ {p : ℝ≥0∞}, MemLp (xi hPK (modularCharacter (G := P)).toHomUnits) p μG →
      ∀ x y : H, IsFiniteVector (linearRepresentation βK) x →
        IsFiniteVector (linearRepresentation βK) y → MemLp (fun g : G => ⟪x, β g y⟫_ℂ) p μG

theorem memLp_coinducedHilbertFiniteCoefficient [FiniteDimensional ℂ V] :
    CoinducedHilbertFiniteCoefficientStatement π hPK μG μP b hb hnorm hmod := by
  intro hP hπ p hxi x y hx hy
  obtain ⟨f, rfl⟩ := mem_range_coinducedHilbertEmbedding_of_isFiniteVector π hPK hP hπ
    μG μP b hb hnorm hmod x hx
  obtain ⟨e, rfl⟩ := mem_range_coinducedHilbertEmbedding_of_isFiniteVector π hPK hP hπ
    μG μP b hb hnorm hmod y hy
  exact memLp_coinducedHilbertCoefficient hPK hP μG μP b hb hnorm π hmod hxi f e

end Langlands.Archimedean
