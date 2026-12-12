import Langlands.Algebra.ComplexifiedLieSubalgebra
import Langlands.Representation.RealReductive.Vogan.RealParabolicLie

/-!
# Levi projection of a real parabolic

The contraction projection restricts to a Lie homomorphism on the
parabolic, acting as the identity on the Levi algebra and killing the
nilradical. The projection commutes with the compact parabolic subgroup.
-/

open scoped TensorProduct
open Langlands.Algebra (complexifiedLieSubalgebraEquiv)
open Langlands.Algebra.LieCentralRadical

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

theorem leviProjection_fixes_levi {X : 𝔸} (hX : X ∈ P.leviLie) :
    P.leviProjection X = X := by
  apply P.leviProjection_of_commute
  rw [P.coe_regularUnit]
  exact Commute.exp_left ((P.mem_leviLie.mp hX).2 P.regular P.regular_mem).symm

theorem leviProjection_kills_nilradical {X : 𝔸} (hX : X ∈ P.nilradical) :
    P.leviProjection X = 0 :=
  P.leviProjection_of_mem_contractionSpace (P.nilradical_le_contractionSpace hX)

private theorem leviProjection_mem_levi {X : 𝔸} (hX : X ∈ P.parabolicSubalgebra) :
    P.leviProjection X ∈ P.leviLie := by
  rw [P.parabolicSubalgebra_eq] at hX
  obtain ⟨L, hL, N, hN, rfl⟩ := Submodule.mem_sup.mp hX
  rwa [map_add, P.leviProjection_fixes_levi hL, P.leviProjection_kills_nilradical hN, add_zero]

private theorem leviProjection_bracket {X Y : 𝔸} (hX : X ∈ P.parabolicSubalgebra)
    (hY : Y ∈ P.parabolicSubalgebra) :
    P.leviProjection ⁅X, Y⁆ = ⁅P.leviProjection X, P.leviProjection Y⁆ := by
  rw [P.parabolicSubalgebra_eq] at hX hY
  obtain ⟨L, hL, N, hN, rfl⟩ := Submodule.mem_sup.mp hX
  obtain ⟨M, hM, T, hT, rfl⟩ := Submodule.mem_sup.mp hY
  have hNM : ⁅N, M⁆ ∈ P.nilradical := by
    rw [← lie_skew N M]
    exact P.nilradical.neg_mem
      (P.parabolic_bracket_mem_nilradical (P.leviLie_le_parabolicSubalgebra hM) hN)
  have hLT : ⁅L + N, T⁆ ∈ P.nilradical :=
    P.parabolic_bracket_mem_nilradical (P.parabolicSubalgebra.add_mem
      (P.leviLie_le_parabolicSubalgebra hL) (P.nilradical_le_parabolicSubalgebra hN)) hT
  have hLM : ⁅L, M⁆ ∈ P.leviLie := P.lie_mem_leviLie hL hM
  rw [lie_add, add_lie L N M]
  simp only [map_add, P.leviProjection_fixes_levi hL, P.leviProjection_fixes_levi hM,
    P.leviProjection_kills_nilradical hN, P.leviProjection_kills_nilradical hT,
    P.leviProjection_kills_nilradical hNM, P.leviProjection_kills_nilradical hLT,
    P.leviProjection_fixes_levi hLM, add_zero]

/-- The Levi embedding into the real parabolic. -/
def realParabolicLeviInclusion : P.leviLieSubalgebra →ₗ⁅ℝ⁆ P.realParabolicLie where
  toLinearMap := P.leviInclusion.toLinearMap.codRestrict P.realParabolicLie.toSubmodule
    fun X => P.leviLie_le_parabolicSubalgebra X.prop
  map_lie' := fun {X Y} => Subtype.ext (LieHom.map_lie P.leviInclusion X Y)

/-- Projection from the real parabolic onto the real Levi algebra. -/
def realParabolicLeviProjection : P.realParabolicLie →ₗ⁅ℝ⁆ P.leviLieSubalgebra where
  toLinearMap :=
    (P.leviProjection.comp (R.lieAlgebra.incl.toLinearMap.comp
      P.realParabolicLie.incl.toLinearMap)).codRestrict P.leviLieSubalgebra.toSubmodule
      fun X => P.leviProjection_mem_levi X.prop
  map_lie' {X Y} := Subtype.ext (P.leviProjection_bracket X.prop Y.prop)

@[simp]
theorem realParabolicLeviProjection_inclusion (X : P.leviLieSubalgebra) :
    P.realParabolicLeviProjection (P.realParabolicLeviInclusion X) = X :=
  Subtype.ext (P.leviProjection_fixes_levi X.prop)

theorem realParabolicLeviProjection_nil {X : R.lieAlgebra} (hX : (X : 𝔸) ∈ P.nilradical) :
    P.realParabolicLeviProjection ⟨X, P.nilradical_le_parabolicSubalgebra hX⟩ = 0 :=
  Subtype.ext (P.leviProjection_kills_nilradical hX)

/-- The parabolic projection after scalar extension. -/
def complexParabolicLeviProjection :
    P.complexParabolicLie →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] P.leviLieSubalgebra) :=
  (baseChangeHom (K := ℂ) P.realParabolicLeviProjection).comp
    (complexifiedLieSubalgebraEquiv P.realParabolicLie).symm.toLieHom

theorem complexParabolicLeviProjection_tmul (z : ℂ) (X : P.realParabolicLie) :
    P.complexParabolicLeviProjection
        (complexifiedLieSubalgebraEquiv P.realParabolicLie (z ⊗ₜ[ℝ] X)) =
      z ⊗ₜ[ℝ] P.realParabolicLeviProjection X := by
  change baseChangeHom (K := ℂ) P.realParabolicLeviProjection
    ((complexifiedLieSubalgebraEquiv P.realParabolicLie).symm
      (complexifiedLieSubalgebraEquiv P.realParabolicLie (z ⊗ₜ[ℝ] X))) = _
  rw [LieEquiv.symm_apply_apply, baseChangeHom_tmul]

theorem leviProjection_ad_of_mem_compact_parabolic {g : G}
    (hg : g ∈ R.maximalCompact) (hp : g ∈ P.parabolicSubgroup)
    {X : 𝔸} (hX : X ∈ P.parabolicSubalgebra) :
    P.leviProjection (R.ad g X) = R.ad g (P.leviProjection X) := by
  rw [P.parabolicSubalgebra_eq] at hX
  obtain ⟨L, hL, N, hN, rfl⟩ := Submodule.mem_sup.mp hX
  simp only [map_add, P.leviProjection_fixes_levi hL, P.leviProjection_kills_nilradical hN,
    add_zero, P.leviProjection_fixes_levi (P.ad_mem_leviLie hg hp hL),
    P.leviProjection_kills_nilradical (P.ad_mem_nilradical_of_mem_compact_parabolic hg hp hN)]

/-- The Lie projection onto the Levi splits the Levi inclusion, kills the
nilradical, and commutes with the adjoint action of the compact parabolic. -/
def RealParabolicLeviProjectionStatement : Prop :=
  (∀ X : P.leviLieSubalgebra,
    P.realParabolicLeviProjection (P.realParabolicLeviInclusion X) = X) ∧
  (∀ (X : R.lieAlgebra) (hX : (X : 𝔸) ∈ P.nilradical),
    P.realParabolicLeviProjection ⟨X, P.nilradical_le_parabolicSubalgebra hX⟩ = 0) ∧
  ∀ g ∈ R.maximalCompact, g ∈ P.parabolicSubgroup → ∀ X ∈ P.parabolicSubalgebra,
    P.leviProjection (R.ad g X) = R.ad g (P.leviProjection X)

theorem realParabolicLeviProjectionStatement : P.RealParabolicLeviProjectionStatement :=
  ⟨P.realParabolicLeviProjection_inclusion, fun _ => P.realParabolicLeviProjection_nil,
    fun _ hg hp _ hX => P.leviProjection_ad_of_mem_compact_parabolic hg hp hX⟩

#check RealParabolicLeviProjectionStatement

end Langlands.RealReductive.ParabolicPair
