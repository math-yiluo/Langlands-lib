import Langlands.Representation.RealReductive.SmoothInductionReconstruction
import Langlands.Representation.RealReductive.SmoothInductionFrechet

/-! # Smooth normalized induction and the smooth vectors in Hilbert induction -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Function _root_.Topology
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)

local notation "S" => P.normalizedInductionSmooth σ ν
local notation "p₀" => MonoidHom.id G
local notation "hp₀" => isFiniteCentralCover_id G
local notation "K" => R.maximalCompact
local notation "γ" => R.coverOneParameter p₀

local instance : CompactSpace ↥(R.coverMaximalCompact p₀) := inferInstanceAs (CompactSpace ↥K)

open MeasureTheory HilbertSmooth Multiplicative

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

local notation "μ" => R.maximalCompactHaar
local notation "LpK" => Lp σ.Space 2 μ
local notation "π" => P.normalizedInduction σ ν
local notation "V" => P.normalizedInductionSpace σ ν
local notation "H" => HilbertSmooth R π
local notation "𝔨" => R.realKAlgebra
local notation "J" => ContinuousMap.toLp (E := σ.Space) 2 μ ℂ

set_option maxHeartbeats 650000

open Filter

local notation "ι" => P.normalizedInductionEmbed σ ν
local notation "D" => P.smoothInductionDerivative σ ν

theorem injective_normalizedInductionEmbed : Injective (ι) := by
  intro x y h
  apply P.injective_normalizedInductionCompactRestriction σ ν
  apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ
  exact congrArg Subtype.val h

theorem continuous_smoothInductionDerivative (X : R.lieAlgebra) :
    Continuous[P.smoothInductionTopology σ ν, P.smoothInductionTopology σ ν] (D X) :=
  continuous_coverInducedSectionLeftDerivative p₀ P hp₀ (P.idCoverRep σ) ν (-X)

variable (hσ : σ.IsUnitary)

include hσ in
theorem hasLieDerivative_normalizedInductionEmbed (X : R.lieAlgebra) (F : S) :
    HasLieDerivativeFrechet R (π).toFrechet X (ι F) (ι (D X F)) := by
  let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
  have h : Tendsto (fun t : ℝ => (↑t⁻¹ : ℂ) •
      (P.normalizedInductionTranslation σ ν (R.exp (t • X)) F - F)) (𝓝[≠] 0) (𝓝 (D X F)) :=
    P.hasLieDerivative_smoothInduction σ ν hσ X F
  refine (((P.continuous_normalizedInductionEmbed σ ν).tendsto (D X F)).comp h).congr fun t => ?_
  change ι ((↑t⁻¹ : ℂ) • (P.normalizedInductionTranslation σ ν (R.exp (t • X)) F - F)) =
    (↑t⁻¹ : ℂ) • (P.normalizedInductionRep σ ν (R.exp (t • X)) (ι F) - ι F)
  rw [map_smul, map_sub, P.normalizedInductionRep_embed]

include hσ in
theorem normalizedInductionEmbed_mem_smooth (F : S) :
    ι F ∈ smoothVectorsFrechet R (π).toFrechet := by
  let T : S →ₗ[ℂ] (π).toFrechet.Space := ι
  have h : LinearMap.range T ≤ smoothVectorsFrechet R (π).toFrechet := by
    apply le_smoothVectorsFrechet
    rintro _ ⟨A, rfl⟩ X
    exact ⟨T (D X A), ⟨_, rfl⟩, P.hasLieDerivative_normalizedInductionEmbed σ ν hσ X A⟩
  exact h ⟨F, rfl⟩

/-- Realization of sections by their compact Haar classes, with all Hilbert derivatives. -/
def smoothInductionToHilbert : S →ₗ[ℂ] H :=
  (toSmooth R π).symm.toLinearMap.comp
    ((ι).codRestrict (smoothVectorsFrechet R (π).toFrechet)
      (P.normalizedInductionEmbed_mem_smooth σ ν hσ))

local notation "T" => P.smoothInductionToHilbert σ ν hσ

theorem derivative_nil_smoothInductionToHilbert (F : S) :
    derivative R π [] (T F) = ι F := rfl

theorem operator_smoothInductionToHilbert (X : R.lieAlgebra) (F : S) :
    operator R π X (T F) = T (D X F) :=
  (toSmooth R π).injective (Subtype.ext
    (P.hasLieDerivative_normalizedInductionEmbed σ ν hσ X F).lieDerivativeFrechet_eq)

theorem continuous_smoothInductionToHilbert :
    Continuous[P.smoothInductionTopology σ ν, inferInstance] (T) := by
  let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
  rw [HilbertSmooth.continuous_iff]
  intro w
  induction w using List.reverseRecOn with
  | nil => exact P.continuous_normalizedInductionEmbed σ ν
  | append_singleton w X ih =>
    simp only [← derivative_operator, P.operator_smoothInductionToHilbert]
    exact ih.comp (P.continuous_smoothInductionDerivative σ ν X)

/-- The topological comparison of all smooth sections with all smooth Hilbert vectors. -/
def smoothInductionHilbertEquiv :
    let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
    S ≃L[ℂ] H := by
  intro
  exact
    { (T) with
      toFun := T
      invFun := P.smoothInductionReconstruct σ ν
      left_inv := fun F => P.injective_normalizedInductionEmbed σ ν
        (P.embed_smoothInductionReconstruct σ ν (T F))
      right_inv := fun x => (toSmooth R π).injective
        (Subtype.ext (P.embed_smoothInductionReconstruct σ ν x))
      continuous_toFun := P.continuous_smoothInductionToHilbert σ ν hσ
      continuous_invFun := P.continuous_smoothInductionReconstruct σ ν hσ }

theorem smoothInductionHilbertEquiv_apply (F : S) :
    derivative R π [] (P.smoothInductionHilbertEquiv σ ν hσ F) = ι F := rfl

theorem smoothInductionHilbertEquiv_apply_action (g : G) (F : S) :
    P.smoothInductionHilbertEquiv σ ν hσ (P.normalizedInductionTranslation σ ν g F) =
      action R π g (P.smoothInductionHilbertEquiv σ ν hσ F) :=
  (toSmooth R π).injective (Subtype.ext (P.normalizedInductionRep_embed σ ν g F).symm)

theorem smoothInductionHilbertEquiv_symm_apply (x : H) (g : G) :
    let : TopologicalSpace ↥S := P.smoothInductionTopology σ ν
    ((P.smoothInductionHilbertEquiv σ ν hσ).symm x).val g =
      P.smoothHilbertEvaluation σ ν (action R π g⁻¹ x) := by
  intro
  rfl

end Langlands.RealReductive.ParabolicPair
