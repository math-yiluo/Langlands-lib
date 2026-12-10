import Langlands.Representation.RealReductive.ParabolicNilradicalContraction
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup

/-! # The complexified nilradical and its action on a `(𝔤_ℂ, K)`-module

For a parabolic pair `P` with nilradical `𝔫`, this file defines the complex Lie subalgebra
`𝔫_ℂ = ℂ ⊗_ℝ 𝔫` of `𝔤_ℂ`, the descending chain `𝔫_ℂ^k X` of a `(𝔤_ℂ, K)`-module `X`, and finite
generation of `X` over `U(𝔫_ℂ)`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace ParabolicPair

variable (P : ParabolicPair R)

section Contraction

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- The nilradical is closed under the commutator: both factors are contracted to zero by the
inverse powers of conjugation by `exp H₀`, hence so are their products. -/
theorem mul_sub_mul_mem_nilradical {X Y : 𝔸} (hX : X ∈ P.nilradical)
    (hY : Y ∈ P.nilradical) : X * Y - Y * X ∈ P.nilradical := by
  rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace] at hX hY ⊢
  have hprod {a b : 𝔸} (ha : a ∈ contractionSpace P.regularUnit)
      (hb : b ∈ contractionSpace P.regularUnit) : a * b ∈ contractionSpace P.regularUnit := by
    rw [mem_contractionSpace] at ha hb ⊢
    simpa only [unitConjugation_mul, mul_zero] using ha.mul hb
  refine ⟨?_, Submodule.sub_mem _ (hprod hX.2 hY.2) (hprod hY.2 hX.2)⟩
  have h := R.lieAlgebra.lie_mem (x := X) (y := Y) hX.1 hY.1
  rwa [Ring.lie_def] at h

end Contraction

/-- **The complexified nilradical** `𝔫_ℂ = ℂ ⊗_ℝ 𝔫`: the complex span in
`complexLieAlgebra = ℂ ⊗_ℝ 𝔤` of the vectors `1 ⊗ Y` with `Y ∈ 𝔫`
(`Submodule.baseChange`), closed under the bracket since
`⁅a ⊗ X, b ⊗ Y⁆ = a b ⊗ ⁅X, Y⁆` and `𝔫` is closed under the commutator. -/
def complexNilradical : LieSubalgebra ℂ R.complexLieAlgebra :=
  { toSubmodule := (P.nilradical.comap R.lieAlgebra.incl.toLinearMap).baseChange ℂ
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      induction a using TensorProduct.inductionOn with
      | tmul c k =>
        induction b using TensorProduct.inductionOn with
        | tmul d k' =>
          rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
            LieAlgebra.ExtendScalars.bracket_tmul]
          refine Submodule.tmul_mem_baseChange_of_mem _ ?_
          show ((⁅(k : R.lieAlgebra), (k' : R.lieAlgebra)⁆ : R.lieAlgebra) : 𝔸) ∈ P.nilradical
          rw [LieSubalgebra.coe_bracket, Ring.lie_def]
          exact P.mul_sub_mul_mem_nilradical k.2 k'.2
        | add b₁ b₂ h₁ h₂ => rw [map_add, lie_add]; exact Submodule.add_mem _ h₁ h₂
      | add a₁ a₂ h₁ h₂ => rw [map_add, add_lie]; exact Submodule.add_mem _ h₁ h₂ }

/-- The underlying subspace of `complexNilradical` is the base change of the nilradical. -/
theorem complexNilradical_toSubmodule :
    P.complexNilradical.toSubmodule =
      (P.nilradical.comap R.lieAlgebra.incl.toLinearMap).baseChange ℂ :=
  rfl

/-- `1 ⊗ Y` lies in the complexified nilradical for `Y` in the nilradical. -/
theorem one_tmul_mem_complexNilradical {Y : R.lieAlgebra} (hY : (Y : 𝔸) ∈ P.nilradical) :
    ((1 : ℂ) ⊗ₜ[ℝ] Y : R.complexLieAlgebra) ∈ P.complexNilradical :=
  Submodule.tmul_mem_baseChange_of_mem _ hY

end ParabolicPair

namespace GKModule

/-- **The subspaces `𝔫_ℂ^k X`**: `𝔫_ℂ^0 X = X`, and `𝔫_ℂ^(k+1) X` is the complex span of the
vectors `Y · x` with `Y ∈ 𝔫_ℂ` and `x ∈ 𝔫_ℂ^k X`. -/
def nilradicalPower (P : ParabolicPair R) (X : GKModule.{u, v, w} R) :
    ℕ → Submodule ℂ X.Space
  | 0 => ⊤
  | k + 1 => Submodule.span ℂ
      {x | ∃ Y ∈ P.complexNilradical, ∃ z ∈ nilradicalPower P X k, x = X.lieAction Y z}

theorem nilradicalPower_zero (P : ParabolicPair R) (X : GKModule.{u, v, w} R) :
    X.nilradicalPower P 0 = ⊤ :=
  rfl

theorem nilradicalPower_succ (P : ParabolicPair R) (X : GKModule.{u, v, w} R) (k : ℕ) :
    X.nilradicalPower P (k + 1) = Submodule.span ℂ
      {x | ∃ Y ∈ P.complexNilradical, ∃ z ∈ X.nilradicalPower P k, x = X.lieAction Y z} :=
  rfl

/-- Finite generation over `U(𝔫_ℂ)` for the action extending the restriction of the Lie
algebra action to the complexified nilradical. -/
def IsNilradicalFinitelyGenerated (P : ParabolicPair R) (X : GKModule.{u, v, w} R) : Prop :=
  letI : Module (UniversalEnvelopingAlgebra ℂ P.complexNilradical) X.Space :=
    Module.compHom X.Space
      (UniversalEnvelopingAlgebra.lift ℂ (X.lieAction.comp P.complexNilradical.incl)).toRingHom
  Module.Finite (UniversalEnvelopingAlgebra ℂ P.complexNilradical) X.Space

end GKModule

end Langlands.RealReductive

end
