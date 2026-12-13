import Langlands.Representation.RealReductive.AlgebraicSubquotientTheoremProof
import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientReductionProof
import Langlands.Representation.RealReductive.ChamberExpansionVanishingProof
import Langlands.Representation.RealReductive.CoefficientAsymptoticsProof
import Langlands.Representation.RealReductive.LanglandsClassification.DiscreteSeriesRealizationReductionProof
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedRealizationFromDiscreteSeriesInputs
import Langlands.Representation.RealReductive.OsborneFiniteGenerationProof
import Langlands.Representation.RealReductive.SubquotientGlobalizationProof
import Langlands.Representation.RealReductive.UnitaryInductionTemperedProof
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule

/-! # Infinitesimal unitarity from weak inequalities on minimal coinvariants -/

noncomputable section

open MeasureTheory Langlands.Archimedean
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- The nonnegative exponent condition gives a tempered model. -/
theorem temperedModel_of_nonnegative_exponents (R : RealReductiveGroup A G) :
    TemperedRealizationFromMinimalExponentsStatement.{u,v,w,w'} R :=
  temperedRealizationFromDiscreteSeriesInputs
    (casselmanNilradicalQuotientReduction osborneFiniteGeneration algebraicSubquotientTheorem
      subquotientGlobalization chamberExpansionVanishing coefficientAsymptotics)
    unitaryInductionTempered (fun P => discreteSeriesRealizationReduction coefficientAsymptotics
      algebraicSubquotientTheorem A _ P.zeroLevi)

namespace GKModule

variable (X : GKModule.{u,v,w} R) (P : ParabolicPair R)

/-- Weak lower bound by the half-sum on the ordinary quotient by the nilradical,
expressed in terms of scalar quotient functionals before normalization. -/
def HasWeakCoinvariantsAt : Prop :=
  ∀ (f : X.Space →ₗ[ℂ] ℂ), f ≠ 0 → X.nilradicalPower P 1 ≤ f.ker →
  ∀ η : P.splitPart →ₗ[ℝ] ℂ,
    (∀ (H : P.splitPart) (x : X.Space),
      f (X.lieAction ((1 : ℂ) ⊗ₜ[ℝ] (⟨(H : A), P.splitPart_le H.2⟩ : R.lieAlgebra)) x) =
        η H * f x) →
    ∀ H ∈ P.closedPositiveChamber, H ≠ 0 → P.rho H ≤ (η H).re

theorem nonnegative_of_weakCoinvariantsAt (hs : X.HasWeakCoinvariantsAt P)
    (ν : P.ComplexDual) (hν : ν ∈ X.splitCoinvariantExponents P)
    (H : P.splitPart) (hH : H ∈ P.closedPositiveChamber) : 0 ≤ (ν H).re := by
  by_cases hne : H = 0
  · simp [hne]
  have hproper : X.splitCharacterRelations P ν ≠ ⊤ := hν
  obtain ⟨f, hf, hker⟩ :=
    (X.splitCharacterRelations P ν).exists_dual_map_eq_bot_of_lt_top hproper.lt_top inferInstance
  have hle : X.splitCharacterRelations P ν ≤ LinearMap.ker f := by
    rw [← Submodule.comap_bot, ← Submodule.map_le_iff_le_comap, hker]
  have hw := (X.splitCharacterRelations_le_ker_iff P ν f).mp hle
  let N := X.nilradicalPower P 1
  let g := f.comp N.mkQ
  have hg : g ≠ 0 := by
    intro hz
    apply hf
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := N.mkQ_surjective q
    exact LinearMap.congr_fun hz x
  have hk : N ≤ g.ker := by
    intro x hx
    change f (N.mkQ x) = 0
    have hzero : N.mkQ x = 0 := LinearMap.mem_ker.mp (by rwa [Submodule.ker_mkQ])
    rw [hzero, map_zero]
  let η : P.splitPart →ₗ[ℝ] ℂ := (show P.splitPart →ₗ[ℝ] ℂ from ν) +
    Complex.ofRealCLM.toLinearMap.comp P.rho
  have h := hs g hg hk η (fun Y x => hw Y (N.mkQ x)) H hH hne
  change P.rho H ≤ (ν H + (P.rho H : ℂ)).re at h
  simpa using h

/-- For a group with full zero group the invariant form of the tempered model
pulls back to the original Harish-Chandra module. -/
theorem isUnitarizable_of_weakCoinvariantsAt (hI : R.IsInnerType) (h₀ : R.zeroGroup = ⊤)
    (hirr : X.IsIrreducible) (hadm : X.IsAdmissible) (hp : P.IsMinimal)
    (hs : X.HasWeakCoinvariantsAt P) :
    R.harishChandraPair.IsUnitarizable X.compactAction X.lieAction := by
  obtain ⟨π, hπ, ⟨e,he⟩, μ, hμ, ht⟩ := temperedModel_of_nonnegative_exponents.{u,v,w,w} R
    hI X hirr hadm P hp (X.nonnegative_of_weakCoinvariantsAt P hs)
  have hu : π.IsUnitary := fun g => ht.1 ⟨g, by rw [h₀]; trivial⟩
  have hc := isHarishChandraModuleOf_harishChandra R π.toFrechet
  let b := hilbertForm hu hc.1
  let T : X.compactAction.IntertwiningMap (harishChandraKAction R π.toFrechet) :=
    ⟨e.toLinearMap, fun k => LinearMap.ext (he.1 k)⟩
  refine ⟨b.comap T e.injective, ?_⟩
  rintro _ ⟨Y,rfl⟩ x y
  change b.inner (e.toLinearMap (X.lieAction _ x)) (e y) +
    b.inner (e x) (e.toLinearMap (X.lieAction _ y)) = 0
  rw [he.2, he.2]
  exact hilbertForm_skew hu hc Y (e x) (e y)

end GKModule
end Langlands.RealReductive
