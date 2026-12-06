import Langlands.Shimura.PEL.HarrisKottwitzNormOneGK
import Langlands.Shimura.Unitary.HarrisUnitaryReindex
import Langlands.Shimura.Unitary.HarrisWittCoinvariantSpectrum
import Langlands.Shimura.Unitary.HarrisStabilizerExponential

/-! # The finite split quotient of a Harris pair module in a reindexed chart -/

noncomputable section

open NumberField Algebra Langlands.Archimedean UniversalEnvelopingAlgebra
open scoped Classical TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Algebra.LieEnvelopingEquiv (center enveloping enveloping_generator)
open Langlands.Algebra.RankOneMatrix

universe u v w h b

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {J : Type*} [DecidableEq J] (e : (E →+* ℝ) ≃ J)
  {M : Type h} [AddCommGroup M] [Module ℂ M]

/-- The Lie action transported from the actual Harris pair through the matrix
chart and a reindexing of real places. -/
def harrisReindexedLieAction
    (π : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ M) :
    HarrisLieAlgebra n J →ₗ⁅ℂ⁆ Module.End ℂ M :=
  (π.comp (D.complexLieChartEquiv C).symm.toLieHom).comp (harrisLieReindex e n).symm.toLieHom

section RankOne

variable {r : ℕ} {D₁ : CentralSimpleUnitaryData E F A (r + 2)}
  {C₁ : HarrisSignatureCharts D₁.toSecondKindInvolution (r + 2) Φ}
  {W : Type b} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]

local notation "I" => E →+* ℝ
local notation "d" => C₁.distinguished
local notation "K" => D₁.archimedeanCentralizer C₁
local notation "𝔤" => D₁.complexLieAlgebra
local notation "𝔤I" => HarrisLieAlgebra (r + 2) I
local notation "eK" => D₁.archimedeanCentralizerChartEquiv C₁
local notation "e𝔤" => D₁.complexLieChartEquiv C₁

private theorem chart_isGKModule {ρ : Representation ℂ K M} {π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ M}
    (hgk : (D₁.archimedeanPair C₁).IsGKModule ρ π) :
    (harrisPair (r + 2) I d).IsGKModule
      (ρ.comp (eK).symm.toMonoidHom) (π.comp (e𝔤).symm.toLieHom) := by
  obtain ⟨hfin, hcont, htan, hcov⟩ := hgk
  refine ⟨fun x => ?_, fun x ℓ => ?_, fun γ X hγ x ℓ => ?_, fun k X x => ?_⟩
  · have hspan : FiniteVectors.orbitSpan (ρ.comp (eK).symm.toMonoidHom) x =
        FiniteVectors.orbitSpan ρ x := by
      unfold FiniteVectors.orbitSpan
      congr 1
      exact (eK).symm.surjective.range_comp (fun k => ρ k x)
    unfold FiniteVectors.IsFiniteVector
    rw [hspan]
    exact hfin x
  · exact (hcont x ℓ).comp (continuous_induced_rng.mpr
      ((KottwitzReal.harrisRealChartHomeomorph D₁ C₁).symm.continuous.comp continuous_subtype_val))
  · exact htan _ _ (D₁.archimedeanPair_tangent_of_matrix_tangent C₁ hγ) x ℓ
  · change ρ ((eK).symm k) (π ((e𝔤).symm X) x) =
      π ((e𝔤).symm ((harrisPair (r + 2) I d).ad k X)) (ρ ((eK).symm k) x)
    rw [hcov]
    congr 2
    apply (e𝔤).injective
    change e𝔤 _ = e𝔤 _
    rw [LieEquiv.apply_symm_apply, D₁.complexLieChartEquiv_archimedeanAdjoint C₁,
      MulEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]

private theorem chart_isIrreducibleLieRepresentation
    {ρ : Representation ℂ K M} {π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ M}
    (hgk : (D₁.archimedeanPair C₁).IsGKModule ρ π) (hirr : IsIrreducibleGKModule ρ π) :
    IsIrreducibleLieRepresentation (π.comp (e𝔤).symm.toLieHom) := by
  refine ⟨hirr.1, fun V hV => ?_⟩
  have hLie : ∀ X, ∀ x ∈ V, π X x ∈ V := by
    intro X x hx
    simpa using hV (e𝔤 X) x hx
  exact hirr.2 V (HarishChandraPair.group_stable_of_lie_stable
    (D₁.archimedeanPair_hasTangentOneParameterSubgroups C₁) hgk V hLie) hLie

private theorem chart_lift {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (z : UniversalEnvelopingAlgebra ℂ 𝔤I) :
    lift ℂ (π.comp (e𝔤).symm.toLieHom) z = lift ℂ π (enveloping (e𝔤).symm z) := by
  have heq : lift ℂ (π.comp (e𝔤).symm.toLieHom) =
      (lift ℂ π).comp (enveloping (e𝔤).symm).toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change lift ℂ (π.comp (e𝔤).symm.toLieHom) (UniversalEnvelopingAlgebra.ι ℂ X) =
      lift ℂ π (enveloping (e𝔤).symm (UniversalEnvelopingAlgebra.ι ℂ X))
    rw [enveloping_generator, lift_ι_apply, lift_ι_apply]
    rfl
  exact AlgHom.congr_fun heq z

/-- The finite positive Witt quotient and the split spectral gap in any
reindexing of the Harris chart. -/
theorem harrisReindexedLieAction_finite_split_gap
    (ρ : Representation ℂ K M) (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ M)
    (ξ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hgk : (D₁.archimedeanPair C₁).IsGKModule ρ π) (hirr : IsIrreducibleGKModule ρ π)
    (hcentral : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤), ∃ c : ℂ,
      lift ℂ π z = c • 1 ∧ lift ℂ ξ z = c • 1) :
    let πW := (harrisReindexedLieAction D₁ C₁ e π).comp (harrisWittLie (e d) r)
    FiniteDimensional ℂ (M ⧸ positiveCoinvariantSpan πW) ∧
      ∀ lam, (positiveCoinvariantSplit πW).HasEigenvalue lam → lam.re ≠ (r + 1 : ℕ) := by
  let πI := π.comp (e𝔤).symm.toLieHom
  let ξI := ξ.comp (e𝔤).symm.toLieHom
  let πW := πI.comp (harrisWittLie d r)
  have hwitt : (harrisReindexedLieAction D₁ C₁ e π).comp (harrisWittLie (e d) r) = πW := by
    apply LieHom.ext
    intro X
    change πI ((harrisLieReindex e (r + 2)).symm (harrisWittLie (e d) r X)) =
      πI (harrisWittLie d r X)
    rw [harrisLieReindex_symm_witt]
  dsimp only
  rw [hwitt]
  have hcI (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤I)) :
      ∃ c : ℂ, lift ℂ πI z = c • 1 ∧ lift ℂ ξI z = c • 1 := by
    obtain ⟨c, hcπ, hcξ⟩ := hcentral (center (enveloping (e𝔤).symm) z)
    refine ⟨c, ?_, ?_⟩
    · rw [show πI = π.comp (e𝔤).symm.toLieHom from rfl, chart_lift]
      exact hcπ
    · rw [show ξI = ξ.comp (e𝔤).symm.toLieHom from rfl, chart_lift]
      exact hcξ
  obtain ⟨c, hcπ, _⟩ := hcI (harrisWittCasimir d r)
  have hfinite := (harrisWittCoinvariants_finite_nontrivial d r πI
    (chart_isGKModule hgk) (chart_isIrreducibleLieRepresentation hgk hirr) c hcπ).1
  let : FiniteDimensional ℂ (harrisWittCoinvariants d r πI) := hfinite
  constructor
  · change FiniteDimensional ℂ (M ⧸ positiveCoinvariantSpan (πI.comp (harrisWittLie d r)))
    rw [positiveCoinvariantSpan_harrisWittLie]
    exact hfinite
  · intro lam hlam
    exact re_ne_of_hasEigenvalue_harrisWittCoinvariantSplit d r πI ξI hcI hlam

end RankOne

end Langlands.Shimura
