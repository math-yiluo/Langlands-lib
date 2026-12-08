import Langlands.Covering.CentralCoverWeightedSiegelMeasure
import Langlands.MeasureTheory.Function.L2MeasurableRealization

/-! # Measurable realizations of the weighted covering Hilbert space -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Covering.CentralCover

open Langlands.Global AdelicGroupPoints LeftCosetSpace

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  (σ : rationalSubgroup F G →* E)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "X" => LeftCosetSpace σ.range
local notation "qE" => LeftCosetSpace.mk σ.range

/-- The covering weighted Hilbert space on the lifted rational quotient. -/
abbrev CoverHilbertSpace (ell : RealCharacterDual F P → ℝ)
    (S : Set (RealCharacterDual F P)) :=
  Lp ℂ 2 (coverAutomorphicMeasure hK hπ σ ell S)

/-- Pullback from the lifted rational quotient to the weighted frame is an
isometric linear map. -/
def coverHilbertPullback (ell : RealCharacterDual F P → ℝ)
    (S : Set (RealCharacterDual F P)) :
    CoverHilbertSpace hK hπ σ ell S →ₗᵢ[ℂ] Lp ℂ 2 (coverFrameMeasure hK hπ ell S) :=
  Lp.compMeasurePreservingₗᵢ ℂ qE (measurePreserving_coverFrameToAutomorphic hK hπ ell S)

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
theorem coverHilbertPullback_ae (ell : RealCharacterDual F P → ℝ)
    (S : Set (RealCharacterDual F P)) (v : CoverHilbertSpace hK hπ σ ell S) :
    coverHilbertPullback hK hπ σ ell S v =ᵐ[coverFrameMeasure hK hπ ell S] v ∘ qE :=
  Lp.coeFn_compMeasurePreserving v (measurePreserving_coverFrameToAutomorphic hK hπ ell S)

/-- Lintegral of the squared norm against the covering weighted frame measure. -/
def coverChamberSquareIntegral (ell : RealCharacterDual F P → ℝ)
    (S : Set (RealCharacterDual F P)) (f : E → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂coverFrameMeasure hK hπ ell S

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
theorem coverChamberSquareIntegral_eq_automorphic (ell : RealCharacterDual F P → ℝ)
    (S : Set (RealCharacterDual F P)) {f : X → ℂ} (hf : Measurable f) :
    coverChamberSquareIntegral hK hπ ell S (f ∘ qE) =
      ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂coverAutomorphicMeasure hK hπ σ ell S :=
  (measurePreserving_coverFrameToAutomorphic hK hπ ell S).lintegral_comp (hf.enorm.pow_const _)

/-- The covering weighted Hilbert space has a linear realization by measurable
rationally invariant functions on the covering group. Whenever the enlarged
weighted quotient measure is dominated by the original one, this realization
has the corresponding bound in the enlarged weighted frame norm. -/
def CoverWeightedHilbertRealizationStatement : Prop :=
  ∀ (ell : RealCharacterDual F P → ℝ) (S₀ : Set (RealCharacterDual F P)),
  let ν₀ := coverAutomorphicMeasure hK hπ σ ell S₀
  let B := CoverHilbertSpace hK hπ σ ell S₀
  ∃ s : B →ₗ[ℂ] (X → ℂ), ∃ rep : B →ₗ[ℂ] (E → ℂ),
    (∀ v, Measurable (s v) ∧ (s v) =ᵐ[ν₀] v) ∧
    (∀ v, rep v = s v ∘ qE) ∧
    (∀ v, Measurable (rep v)) ∧
    (∀ v (r : rationalSubgroup F G) x, rep v (σ r * x) = rep v x) ∧
    ∀ (S : Set (RealCharacterDual F P)) (C : ℝ), 0 ≤ C →
    coverAutomorphicMeasure hK hπ σ ell S ≤ ENNReal.ofReal C • ν₀ →
    ∀ v, coverChamberSquareIntegral hK hπ ell S (rep v) < ∞ ∧
      Real.sqrt (coverChamberSquareIntegral hK hπ ell S (rep v)).toReal ≤ Real.sqrt C * ‖v‖

omit [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
theorem coverWeightedHilbertRealization : CoverWeightedHilbertRealizationStatement hK hπ σ := by
  intro ell S₀ ν₀ B
  obtain ⟨s, hs⟩ := Langlands.exists_measurableLp_section ν₀
  let rep : B →ₗ[ℂ] (E → ℂ) := {
    toFun := fun v => s v ∘ qE
    map_add' := fun v w => by rw [map_add]; rfl
    map_smul' := fun z v => by rw [map_smul]; rfl }
  have hrep (v : B) : rep v = s v ∘ qE := rfl
  refine ⟨s, rep, hs, hrep, fun v => (hs v).1.comp (measurable_mk _), ?_, ?_⟩
  · intro v r x
    change s v (qE (σ r * x)) = s v (qE x)
    exact congrArg (s v) (mk_subgroup_mul σ.range ⟨σ r, ⟨r, rfl⟩⟩ x)
  intro S C hC hdom v
  rw [hrep, coverChamberSquareIntegral_eq_automorphic hK hπ σ ell S (hs v).1]
  exact Langlands.squareIntegral_le_of_measure_le_smul hC hdom (hs v).2

end Langlands.Covering.CentralCover
