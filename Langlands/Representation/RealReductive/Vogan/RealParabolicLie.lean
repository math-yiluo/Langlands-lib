import Langlands.Algebra.ComplexifiedCartan
import Langlands.Algebra.PBWCoinductionIntersection
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicCoinvariants
import Langlands.Representation.RealReductive.ParabolicOrbitGeneration

/-!
# The real parabolic Lie algebra and the compact Lie algebra

The complexification of a real parabolic is a complex Lie subalgebra.
Its sum with the complex compact Lie algebra is the full complex Lie
algebra. This is the sum used in the PBW restriction of coinduction.
-/

open scoped TensorProduct
open Langlands.Algebra.UniversalEnveloping

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open private mul_sub_mul_mem_nilradical_of_mem_leviLie
  from Langlands.Representation.RealReductive.LanglandsClassification.ParabolicCoinvariants

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

theorem parabolicSubalgebra_le_ambientLieAlgebra :
    P.parabolicSubalgebra ≤ R.lieAlgebra.toSubmodule := by
  rw [P.parabolicSubalgebra_eq, P.nilradical_eq_lieAlgebra_inf_contractionSpace]
  exact sup_le (fun _ hx => (P.mem_leviLie.mp hx).1) inf_le_left

/-- The nilradical is an ideal in the parabolic Lie algebra. -/
theorem parabolic_bracket_mem_nilradical {X Y : 𝔸}
    (hX : X ∈ P.parabolicSubalgebra) (hY : Y ∈ P.nilradical) : ⁅X, Y⁆ ∈ P.nilradical := by
  rw [P.parabolicSubalgebra_eq] at hX
  obtain ⟨L, hL, N, hN, rfl⟩ := Submodule.mem_sup.mp hX
  rw [add_lie]
  exact P.nilradical.add_mem
    (mul_sub_mul_mem_nilradical_of_mem_leviLie P ⟨L, hL⟩ hY)
    (P.mul_sub_mul_mem_nilradical hN hY)

/-- The real Lie subalgebra of the parabolic, embedded in the ambient Lie algebra. -/
def realParabolicLie : LieSubalgebra ℝ R.lieAlgebra where
  toSubmodule := P.parabolicSubalgebra.comap R.lieAlgebra.incl.toLinearMap
  lie_mem' {X Y} hX hY := by
    change ⁅(X : 𝔸), (Y : 𝔸)⁆ ∈ P.parabolicSubalgebra
    change (X : 𝔸) ∈ P.parabolicSubalgebra at hX
    change (Y : 𝔸) ∈ P.parabolicSubalgebra at hY
    rw [P.parabolicSubalgebra_eq] at hX hY
    obtain ⟨L, hL, N, hN, hX⟩ := Submodule.mem_sup.mp hX
    obtain ⟨L', hL', N', hN', hY⟩ := Submodule.mem_sup.mp hY
    rw [← hX, ← hY, lie_add, add_lie]
    refine P.parabolicSubalgebra.add_mem (P.parabolicSubalgebra.add_mem
      (P.leviLie_le_parabolicSubalgebra (P.lie_mem_leviLie hL hL')) ?_) ?_
    · rw [← lie_skew N L']
      exact P.nilradical_le_parabolicSubalgebra
        (P.nilradical.neg_mem (P.parabolic_bracket_mem_nilradical
          (P.leviLie_le_parabolicSubalgebra hL') hN))
    · exact P.nilradical_le_parabolicSubalgebra
        (P.parabolic_bracket_mem_nilradical (P.parabolicSubalgebra.add_mem
          (P.leviLie_le_parabolicSubalgebra hL) (P.nilradical_le_parabolicSubalgebra hN)) hN')

/-- The complex Lie subalgebra of the real parabolic. -/
def complexParabolicLie : LieSubalgebra ℂ R.complexLieAlgebra :=
  P.realParabolicLie.complexification

theorem one_tmul_mem_complexParabolicLie {X : R.lieAlgebra}
    (hX : (X : 𝔸) ∈ P.parabolicSubalgebra) :
    (1 : ℂ) ⊗ₜ[ℝ] X ∈ P.complexParabolicLie :=
  (P.realParabolicLie.complexificationOfReal ⟨X, hX⟩).prop

theorem complexParabolicLie_sup_compact :
    P.complexParabolicLie.toSubmodule ⊔ R.kAlgebra.toSubmodule = ⊤ := by
  apply top_unique
  intro X hX
  clear hX
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    obtain ⟨Y, Z, hY, hZ, rfl⟩ := P.exists_lie_eq_parabolic_add_compact X
    rw [TensorProduct.tmul_add]
    apply Submodule.add_mem_sup
    · change z ⊗ₜ[ℝ] Y ∈ P.complexParabolicLie
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
        P.complexParabolicLie.smul_mem z (P.one_tmul_mem_complexParabolicLie hY)
    · rw [R.kAlgebra_toSubmodule]
      exact Submodule.tmul_mem_baseChange_of_mem _ hZ
  | add X Y hX hY => exact Submodule.add_mem _ hX hY

variable {E : Type w} [AddCommGroup E] [Module ℂ E]

/-- For a real parabolic, restriction to the compact Lie algebra identifies
Lie coinduced maps with maps covariant along the compact intersection. -/
def RealParabolicPBWRestrictionStatement : Prop :=
  ∀ (P : ParabolicPair R) (ρ : UniversalEnvelopingAlgebra ℂ P.complexParabolicLie →ₐ[ℂ] Module.End ℂ E),
    Function.Bijective (restrictToIntersection P.complexParabolicLie R.kAlgebra ρ)

theorem realParabolicPBWRestriction : RealParabolicPBWRestrictionStatement (R := R) (E := E) :=
  fun P ρ => pbwCoinductionIntersection ℂ R.complexLieAlgebra E
    P.complexParabolicLie R.kAlgebra ρ P.complexParabolicLie_sup_compact

#check RealParabolicPBWRestrictionStatement

end Langlands.RealReductive.ParabolicPair
