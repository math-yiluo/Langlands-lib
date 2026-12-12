import Langlands.Algebra.LieCasimir
import Langlands.Representation.Archimedean.HarishChandraCharacterDistribution
import Langlands.Representation.Archimedean.HarishChandraEnvelopingAdjoint
import Langlands.Representation.Archimedean.HarishChandraFixedSliceForm
import Langlands.Representation.Archimedean.HarishChandraIntegratedEnvelopingAction

/-! # The trace equation for the Harish-Chandra class Casimir -/

open MeasureTheory Set UniversalEnvelopingAlgebra
open scoped ContDiff TensorProduct

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Algebra Langlands.Algebra.LieCasimir Langlands.Analysis
open Langlands.Analysis.OperatorIdeals Langlands.Geometry.Manifold

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ

private def realEnvelopingLieGenerator : 𝔤 →ₗ⁅ℝ⁆ 𝔘 where
  toLinearMap := ((ι ℂ (L := 𝔤ℂ)).toLinearMap.restrictScalars ℝ).comp
    (TensorProduct.mk ℝ ℂ 𝔤 1)
  map_lie' := by
    intro x y
    change ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆) = ⁅ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] x), ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] y)⁆
    rw [← LieHom.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, one_mul]

/-- The Casimir of the real invariant pairing in the complex enveloping algebra. -/
def harishChandraCasimir (hclass : IsHarishChandraClass (G := G) I) : 𝔘 :=
  casimirImage (harishChandraInvariantForm I hclass) (harishChandraInvariantForm_nondegenerate I hclass)
    (Module.finBasis ℝ 𝔤) (realEnvelopingLieGenerator (G := G) I)

theorem harishChandraCasimir_eq_sum {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (hclass : IsHarishChandraClass (G := G) I) (b : Module.Basis ι₀ ℝ 𝔤) :
    harishChandraCasimir I hclass =
      ∑ i, ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] b i) *
        ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] (harishChandraInvariantForm I hclass).dualBasis
          (harishChandraInvariantForm_nondegenerate I hclass) b i) :=
  casimirImage_basis_independent _ _ (Module.finBasis ℝ 𝔤) b (realEnvelopingLieGenerator I)

theorem harishChandraCasimir_mem_center (hclass : IsHarishChandraClass (G := G) I) :
    harishChandraCasimir I hclass ∈ Subalgebra.center ℂ 𝔘 := by
  let C := harishChandraCasimir I hclass
  let S := Subalgebra.centralizer ℂ {C}
  have hReal (X : 𝔤) : ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) * C = C * ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) :=
    casimirImage_commutes_generator _ _ (harishChandraInvariantForm_apply_lie I hclass)
      (Module.finBasis ℝ 𝔤) (realEnvelopingLieGenerator I) X
  have hGen (X : 𝔤ℂ) : ι ℂ X ∈ S := by
    induction X using TensorProduct.inductionOn with
    | tmul c X =>
      have h : ι ℂ (c ⊗ₜ[ℝ] X) = c • ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h]
      refine S.smul_mem ?_ c
      apply (Subalgebra.mem_centralizer_iff ℂ).mpr
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      exact (hReal X).symm
    | add X Y hX hY => simpa only [map_add] using S.add_mem hX hY
  have hAll : Algebra.adjoin ℂ (Set.range (ι ℂ : 𝔤ℂ → 𝔘)) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact hGen x
  rw [enveloping_adjoin_range] at hAll
  apply Subalgebra.mem_center_iff.mpr
  intro u
  exact ((Subalgebra.mem_centralizer_iff ℂ).mp
    (hAll (show u ∈ (⊤ : Subalgebra ℂ 𝔘) from trivial)) _ (Set.mem_singleton C)).symm

theorem adjointEnveloping_harishChandraCasimir (hclass : IsHarishChandraClass (G := G) I) (g : G) :
    adjointEnveloping I g (harishChandraCasimir I hclass) = harishChandraCasimir I hclass :=
  adjointEnveloping_fixes_center I hclass.2.2.1 g _ fun u =>
    ((Subalgebra.mem_center_iff.mp (harishChandraCasimir_mem_center I hclass)) u).symm

section Tests

variable [I.Boundaryless]

/-- The second-order Casimir operator on manifold test functions. -/
def leftCasimirTestAction (hclass : IsHarishChandraClass (G := G) I) :
    Module.End ℂ (ManifoldTestFunction I G) :=
  leftRegularTestEnvelopingAction I (harishChandraCasimir I hclass)

theorem leftCasimirTestAction_eq_sum {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (hclass : IsHarishChandraClass (G := G) I) (b : Module.Basis ι₀ ℝ 𝔤)
    (f : ManifoldTestFunction I G) :
    leftCasimirTestAction I hclass f =
      ∑ i, leftRegularTestDerivative I (b i) (leftRegularTestDerivative I
        ((harishChandraInvariantForm I hclass).dualBasis (harishChandraInvariantForm_nondegenerate I hclass) b i) f) := by
  simp only [leftCasimirTestAction, harishChandraCasimir_eq_sum I hclass b, map_sum, map_mul,
    LinearMap.sum_apply, Module.End.mul_apply, leftRegularTestEnvelopingAction_ι_tmul, one_smul]

namespace IrreducibleUnitaryHilbertRepresentation

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The character trace is a scalar eigenfunctional of the Casimir test operator. -/
theorem exists_characterTraceLinear_leftCasimir_eigenvalue
    {K : Subgroup G} (π : IrreducibleUnitaryHilbertRepresentation G K) (μ : Measure G) [μ.IsHaarMeasure]
    (hclass : IsHarishChandraClass (G := G) I)
    (hTrace : ∀ f, IsTraceClass (π.integratedAction I μ f)) :
    ∃ c : ℂ, ∀ f, π.characterTraceLinear I μ hTrace (leftCasimirTestAction I hclass f) =
      c * π.characterTraceLinear I μ hTrace f :=
  π.exists_operatorTrace_enveloping_eigenvalue I μ hTrace (harishChandraCasimir I hclass)
    (fun g => ⟨adjointEnveloping I g, adjointEnveloping_ι_tmul I g,
      adjointEnveloping_harishChandraCasimir I hclass g⟩)

end IrreducibleUnitaryHilbertRepresentation

end Tests

end Langlands.Archimedean
