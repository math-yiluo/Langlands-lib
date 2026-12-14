import Langlands.Representation.RealReductive.ZuckermanTensorMultiplier
import Langlands.Representation.RealReductive.RelativeCohomologyTensor
import Langlands.Representation.RealReductive.ZuckermanSplitting
import Langlands.Representation.RealReductive.HarishChandraTranslationAdjunction

/-! # Tensor identity for the Zuckerman construction -/
noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "K" => R.maximalCompact
local notation "L" => R.complexLieAlgebra
local notation "𝔨" => R.kAlgebra
variable {R} {V : Type w} [AddCommGroup V] [Module ℂ V]
variable (ρ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (E : GKModule.{u,v,w'} R) [FiniteDimensional ℂ E.Space]

theorem diagonal_tensorInsert (x : E.Space) (X : 𝔨) (f : functions R V) :
    diagonal (tensorLieAction ρ E.lieAction) X (tensorInsert V E x f) = tensorInsert V E x (diagonal ρ X f) := by
  apply functions_ext
  intro k
  rw [diagonal_apply, tensorInsert_apply, tensorInsert_apply, diagonal_apply,
    tensorLieAction_tmul, TensorProduct.add_tmul]
  unfold tensorInsert
  rw [leftLie_tensorMultiplier_apply]
  simp only [LinearMap.flip_apply, TensorProduct.mk_apply]
  abel

theorem diagonal_tensorExtract (φ : Module.Dual ℂ E.Space) (X : 𝔨)
    (g : functions R (V ⊗[ℂ] E.Space)) :
    diagonal ρ X (tensorExtract V E φ g) = tensorExtract V E φ (diagonal (tensorLieAction ρ E.lieAction) X g) := by
  rw [← sum_tensorInsert_extract V E (Module.finBasis ℂ E.Space) g]
  simp only [map_sum, diagonal_tensorInsert, tensorExtract_insert, map_smul]

theorem tensorInsert_rightAction (k : K) (x : E.Space) (f : functions R V) :
    tensorInsert V E (E.compactAction k x) (rightAction R V k f) =
      rightAction R _ k (tensorInsert V E x f) := by
  apply functions_ext
  intro l
  simp only [tensorInsert_apply, rightAction_apply, map_mul, Module.End.mul_apply]

theorem tensorInsert_twisted (Y : L) (x : E.Space) (f : functions R V) :
    tensorInsert V E x (twisted ρ Y f) + tensorInsert V E (E.lieAction Y x) f =
      twisted (tensorLieAction ρ E.lieAction) Y (tensorInsert V E x f) := by
  apply functions_ext
  intro k
  simp only [Submodule.coe_add, Pi.add_apply, tensorInsert_apply, twisted_apply,
    tensorLieAction_tmul]
  exact congrArg (fun y => ρ (R.pairAdjoint k Y) (f.val k) ⊗ₜ[ℂ] E.compactAction k x +
    f.val k ⊗ₜ[ℂ] y) (E.compatible.2.2.2 k Y x)

variable (t : LieSubalgebra ℂ R.kAlgebra) (q : ℕ)

/-- The tensor identity on cohomology, induced by $f(k) \otimes kx$. -/
def tensorEquiv : space ρ t q ⊗[ℂ] E.Space ≃ₗ[ℂ] space (tensorLieAction ρ E.lieAction) t q :=
  let b := Module.finBasis ℂ E.Space
  LinearEquiv.ofBijective (onCohomologyTensor t q (tensorInsert V E) (diagonal_tensorInsert ρ E))
    (bijective_onCohomologyTensor t q (tensorInsert V E) (diagonal_tensorInsert ρ E)
      b (fun i => tensorExtract V E (b.coord i)) (fun i => diagonal_tensorExtract ρ E (b.coord i))
      (fun i => tensorExtract_insert V E (b.coord i)) (sum_tensorInsert_extract V E b))

theorem isEquivalent_tensor_gkModule :
    ((gkModule ρ t q).tensor E).IsEquivalent (gkModule (tensorLieAction ρ E.lieAction) t q) := by
  refine ⟨tensorEquiv ρ E t q, ?_, ?_⟩
  · exact onCohomologyTensor_group t q (tensorInsert V E) (diagonal_tensorInsert ρ E)
      (rightAction R V) (rightAction R _) E.compactAction (diagonal_rightAction ρ)
      (diagonal_rightAction (tensorLieAction ρ E.lieAction)) (tensorInsert_rightAction E)
  · exact onCohomologyTensor_lie t q (tensorInsert V E) (diagonal_tensorInsert ρ E)
      (twisted ρ) (twisted (tensorLieAction ρ E.lieAction)) E.lieAction (diagonal_twisted ρ) (diagonal_twisted (tensorLieAction ρ E.lieAction))
      (tensorInsert_twisted ρ E)

end Langlands.RealReductive.Zuckerman
