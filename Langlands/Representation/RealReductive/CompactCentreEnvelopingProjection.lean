import Langlands.Representation.RealReductive.CompactCentreDerivedParameters

/-! # Enveloping algebra projection at a central weight -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct
open UniversalEnvelopingAlgebra

namespace Langlands.RealReductive.CompactCentreDerivedProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : CompactCentreDerivedProduct R)

local notation "𝔷" => LieAlgebra.center ℝ R.lieAlgebra
local notation "𝔡" => P.derivedGroup.complexLieAlgebra
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "Uᴰ" => UniversalEnvelopingAlgebra ℂ 𝔡

/-- Projection onto the Lie centre in the direct sum with the derived algebra. -/
def lieCentreProjection : R.lieAlgebra →ₗ[ℝ] 𝔷 where
  toFun X := ⟨X - P.lieInclusion (P.lieProjection X), P.central_remainder X⟩
  map_add' X Y := Subtype.ext (by
    change (X + Y) - P.lieInclusion (P.lieProjection (X + Y)) =
      (X - P.lieInclusion (P.lieProjection X)) + (Y - P.lieInclusion (P.lieProjection Y))
    simp only [map_add]
    abel)
  map_smul' t X := Subtype.ext (by
    change t • X - P.lieInclusion (P.lieProjection (t • X)) =
      t • (X - P.lieInclusion (P.lieProjection X))
    rw [map_smul, map_smul, smul_sub])

theorem lieCentreProjection_lieInclusion (X : P.derivedGroup.lieAlgebra) :
    P.lieCentreProjection (P.lieInclusion X) = 0 := by
  apply Subtype.ext
  change P.lieInclusion X - P.lieInclusion (P.lieProjection (P.lieInclusion X)) = 0
  rw [P.projection_inclusion, sub_self]

theorem lieCentreProjection_of_mem_centre {X : R.lieAlgebra} (hX : X ∈ 𝔷) :
    P.lieCentreProjection X = ⟨X, hX⟩ := by
  apply Subtype.ext
  change X - P.lieInclusion (P.lieProjection X) = X
  rw [P.lieProjection_eq_zero_of_mem_center hX, map_zero, sub_zero]

private theorem lieCentreProjection_bracket (X Y : R.lieAlgebra) :
    P.lieCentreProjection ⁅X, Y⁆ = 0 := by
  apply Subtype.ext
  change ⁅X, Y⁆ - P.lieInclusion (P.lieProjection ⁅X, Y⁆) = 0
  rw [sub_eq_zero, LieHom.map_lie, LieHom.map_lie]
  have hX := (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra _).mp
    (P.central_remainder X) (P.lieInclusion (P.lieProjection Y))
  have hY := (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra _).mp
    (P.central_remainder Y) X
  rw [lie_sub, sub_eq_zero] at hX hY
  rw [hY, ← lie_skew X (P.lieInclusion (P.lieProjection Y)), hX, lie_skew]

private def shiftedRealGenerator (η : 𝔷 →ₗ[ℝ] ℂ) : R.lieAlgebra →ₗ[ℝ] Uᴰ :=
  (((ι ℂ : 𝔡 →ₗ⁅ℂ⁆ Uᴰ).toLinearMap.restrictScalars ℝ).comp
    ((TensorProduct.mk ℝ ℂ P.derivedGroup.lieAlgebra 1).comp P.lieProjection.toLinearMap)) +
    ((Algebra.linearMap ℂ Uᴰ).restrictScalars ℝ).comp (η.comp P.lieCentreProjection)

private theorem shiftedRealGenerator_apply (η : 𝔷 →ₗ[ℝ] ℂ) (X : R.lieAlgebra) :
    P.shiftedRealGenerator η X =
      ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] P.lieProjection X) + algebraMap ℂ Uᴰ (η (P.lieCentreProjection X)) :=
  rfl

private theorem shiftedRealGenerator_bracket (η : 𝔷 →ₗ[ℝ] ℂ) (X Y : R.lieAlgebra) :
    P.shiftedRealGenerator η ⁅X, Y⁆ = ⁅P.shiftedRealGenerator η X, P.shiftedRealGenerator η Y⁆ := by
  have hleft (c : ℂ) (b : Uᴰ) : ⁅algebraMap ℂ Uᴰ c, b⁆ = 0 :=
    sub_eq_zero.mpr (Algebra.commutes c b)
  have hright (b : Uᴰ) (c : ℂ) : ⁅b, algebraMap ℂ Uᴰ c⁆ = 0 :=
    sub_eq_zero.mpr (Algebra.commutes c b).symm
  simp only [shiftedRealGenerator_apply, P.lieCentreProjection_bracket, map_zero, add_zero,
    add_lie, lie_add, hleft, hright]
  rw [← LieHom.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, one_mul, LieHom.map_lie]

private def shiftedGenerator (η : 𝔷 →ₗ[ℝ] ℂ) : R.complexLieAlgebra →ₗ⁅ℂ⁆ Uᴰ :=
  let F := TensorProduct.AlgebraTensorModule.lift
    (LinearMap.toSpanSingleton ℂ (R.lieAlgebra →ₗ[ℝ] Uᴰ) (P.shiftedRealGenerator η))
  { __ := F
    map_lie' := by
      intro x y
      change F ⁅x, y⁆ = ⁅F x, F y⁆
      have hF (a : ℂ) (X : R.lieAlgebra) : F (a ⊗ₜ[ℝ] X) = a • P.shiftedRealGenerator η X := rfl
      induction x using TensorProduct.inductionOn with
      | tmul a X =>
          induction y using TensorProduct.inductionOn with
          | tmul b Y =>
              rw [LieAlgebra.ExtendScalars.bracket_tmul, hF, hF, hF,
                P.shiftedRealGenerator_bracket, smul_lie, lie_smul, smul_smul]
          | add y₁ y₂ hy₁ hy₂ =>
              rw [lie_add (a ⊗ₜ[ℝ] X) y₁ y₂, map_add, hy₁, hy₂, map_add, lie_add]
      | add x₁ x₂ hx₁ hx₂ => simp only [add_lie, map_add, hx₁, hx₂] }

/-- The induced homomorphism sends the central summand to the chosen scalar weight. -/
def shiftedEnvelopingProjection (η : 𝔷 →ₗ[ℝ] ℂ) : U →ₐ[ℂ] Uᴰ :=
  UniversalEnvelopingAlgebra.lift ℂ (P.shiftedGenerator η)

theorem shiftedEnvelopingProjection_tmul (η : 𝔷 →ₗ[ℝ] ℂ) (a : ℂ) (X : R.lieAlgebra) :
    P.shiftedEnvelopingProjection η (ι ℂ (a ⊗ₜ[ℝ] X)) =
      a • (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] P.lieProjection X) +
        algebraMap ℂ Uᴰ (η (P.lieCentreProjection X))) := by
  rw [shiftedEnvelopingProjection, lift_ι_apply]
  rfl

theorem shiftedEnvelopingProjection_complexInclusion (η : 𝔷 →ₗ[ℝ] ℂ) (Y : 𝔡) :
    P.shiftedEnvelopingProjection η (ι ℂ (P.complexInclusion Y)) = ι ℂ Y := by
  induction Y using TensorProduct.inductionOn with
  | tmul a X =>
      rw [P.complexInclusion_tmul, P.shiftedEnvelopingProjection_tmul,
        P.projection_inclusion, P.lieCentreProjection_lieInclusion, map_zero, map_zero, add_zero,
        ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]

theorem shiftedEnvelopingProjection_surjective (η : 𝔷 →ₗ[ℝ] ℂ) :
    Function.Surjective (P.shiftedEnvelopingProjection η) := by
  let j : Uᴰ →ₐ[ℂ] U := UniversalEnvelopingAlgebra.lift ℂ ((ι ℂ).comp P.complexInclusion)
  have hj : (P.shiftedEnvelopingProjection η).comp j = AlgHom.id ℂ Uᴰ := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro Y
    change P.shiftedEnvelopingProjection η (j (ι ℂ Y)) = ι ℂ Y
    rw [show j (ι ℂ Y) = ι ℂ (P.complexInclusion Y) from lift_ι_apply _ _ _,
      P.shiftedEnvelopingProjection_complexInclusion]
  intro z
  exact ⟨j z, DFunLike.congr_fun hj z⟩

/-- The surjective shifted projection sends the ambient enveloping centre into
the derived enveloping centre. -/
def shiftedEnvelopingCentreProjection (η : 𝔷 →ₗ[ℝ] ℂ) :
    R.envelopingCenter →ₐ[ℂ] P.derivedGroup.envelopingCenter :=
  ((P.shiftedEnvelopingProjection η).comp R.envelopingCenter.val).codRestrict _ (by
    intro z
    change P.shiftedEnvelopingProjection η (z : U) ∈ Subalgebra.center ℂ Uᴰ
    rw [Subalgebra.mem_center_iff]
    intro b
    obtain ⟨a, rfl⟩ := P.shiftedEnvelopingProjection_surjective η b
    rw [← map_mul, ← map_mul]
    exact congrArg (P.shiftedEnvelopingProjection η) (Subalgebra.mem_center_iff.mp z.property a))

end Langlands.RealReductive.CompactCentreDerivedProduct
