import Langlands.Algebra.BaseChangeEigenvectors
import Langlands.Algebra.HarishChandra.ScalarShiftComplexification
import Langlands.Algebra.LieCentralRadicalBaseChange
import Langlands.Representation.RealReductive.ParabolicCartanSum

/-! # The Levi algebra and specialization of its split factor -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Algebra Langlands.Algebra.LieCentralRadical

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The centralizer of the split component, with its Lie bracket. -/
def leviLieSubalgebra : LieSubalgebra ℝ 𝔸 where
  toSubmodule := P.leviLie
  lie_mem' hX hY := P.lie_mem_leviLie hX hY

/-- The inclusion of the real Levi algebra in the ambient Lie algebra. -/
def leviInclusion : P.leviLieSubalgebra →ₗ⁅ℝ⁆ R.lieAlgebra :=
  LieSubalgebra.inclusion fun _ hX => (P.mem_leviLie.mp hX).1

/-- The inclusion of the split part in the Levi algebra. -/
def splitLeviInclusion : P.splitPart →ₗ[ℝ] P.leviLieSubalgebra :=
  Submodule.inclusion P.splitPart_le_leviLie

/-- The trace-orthogonal projection of the Levi algebra onto its split part. -/
def leviSplitProjection : P.leviLieSubalgebra →ₗ[ℝ] P.splitPart :=
  (P.splitProj.comp P.leviLieSubalgebra.incl.toLinearMap).codRestrict P.splitPart
    fun X => P.splitProj_mem X

theorem leviSplitProjection_lie (X Y : P.leviLieSubalgebra) :
    P.leviSplitProjection ⁅X, Y⁆ = 0 := by
  let Z : 𝔸 := ⁅(X : 𝔸), (Y : 𝔸)⁆
  have horth (H : 𝔸) (hH : H ∈ P.splitPart) : involutionTraceForm R.dagger Z H = 0 := by
    change involutionTraceForm R.dagger ((X : 𝔸) * Y - (Y : 𝔸) * X) H = 0
    rw [map_sub, LinearMap.sub_apply, involutionTraceForm_mul_left,
      involutionTraceForm_mul_right, (P.mem_leviLie.mp (P.dagger_mem_leviLie X.prop)).2 H hH,
      sub_self]
  apply Subtype.ext
  change P.splitProj Z = 0
  apply eq_zero_of_involutionTraceForm_self R
  have h := P.involutionTraceForm_sub_splitProj Z (P.splitProj_mem Z)
  rw [map_sub, LinearMap.sub_apply, horth _ (P.splitProj_mem Z), zero_sub, neg_eq_zero] at h
  exact h

variable (hz : ZeroLeviLieAlgebraStatement.{u, v})

/-- The zero Levi factor inside the Levi algebra. -/
def zeroLeviToLevi : P.zeroLevi.lieAlgebra →ₗ⁅ℝ⁆ P.leviLieSubalgebra :=
  LieSubalgebra.inclusion fun X hX => P.mem_leviLie.mpr
    ⟨((hz 𝔸 G R P X).mp hX).choose,
      fun H hH => (((hz 𝔸 G R P X).mp hX).choose_spec H hH).1⟩

theorem leviSplitProjection_zeroLevi (X : P.zeroLevi.lieAlgebra) :
    P.leviSplitProjection (P.zeroLeviToLevi hz X) = 0 := by
  have horth (H : 𝔸) (hH : H ∈ P.splitPart) :
      involutionTraceForm R.dagger X H = 0 := by
    rw [involutionTraceForm_comm, P.involutionTraceForm_of_split _ hH,
      (((hz 𝔸 G R P X).mp X.prop).choose_spec H hH).2, mul_zero]
  apply Subtype.ext
  change P.splitProj X = 0
  apply eq_zero_of_involutionTraceForm_self R
  have h := P.involutionTraceForm_sub_splitProj (X : 𝔸) (P.splitProj_mem X)
  rw [map_sub, LinearMap.sub_apply, horth _ (P.splitProj_mem X), zero_sub, neg_eq_zero] at h
  exact h

/-- The zero Levi projection subtracts the central split component. -/
def leviZeroProjection : P.leviLieSubalgebra →ₗ⁅ℝ⁆ P.zeroLevi.lieAlgebra where
  toLinearMap := (P.leviLieSubalgebra.incl.toLinearMap -
    P.splitProj.comp P.leviLieSubalgebra.incl.toLinearMap).codRestrict
    P.zeroLevi.lieAlgebra.toSubmodule fun X =>
      (hz 𝔸 G R P ((X : 𝔸) - P.splitProj X)).mpr
        (P.sub_splitProj_mem_zeroLeviLieAlgebra X.prop)
  map_lie' := by
    intro X Y
    apply Subtype.ext
    change ⁅(X : 𝔸), (Y : 𝔸)⁆ - P.splitProj ⁅(X : 𝔸), (Y : 𝔸)⁆ =
      ⁅(X : 𝔸) - P.splitProj X, (Y : 𝔸) - P.splitProj Y⁆
    have hproj : P.splitProj ⁅(X : 𝔸), (Y : 𝔸)⁆ = 0 :=
      congrArg Subtype.val (P.leviSplitProjection_lie X Y)
    rw [hproj, sub_zero, sub_lie, lie_sub, lie_sub]
    have h₁ : ⁅(X : 𝔸), P.splitProj Y⁆ = 0 :=
      sub_eq_zero.mpr ((P.mem_leviLie.mp X.prop).2 _ (P.splitProj_mem Y)).eq
    have h₂ : ⁅P.splitProj X, (Y : 𝔸)⁆ = 0 :=
      sub_eq_zero.mpr ((P.mem_leviLie.mp Y.prop).2 _ (P.splitProj_mem X)).eq.symm
    have h₃ : ⁅P.splitProj X, P.splitProj Y⁆ = 0 :=
      sub_eq_zero.mpr (P.commute _ (P.splitProj_mem X) _ (P.splitProj_mem Y))
    rw [h₁, h₂, h₃, sub_zero, sub_self, sub_zero]

theorem leviInclusion_eq_split_add_zero (X : P.leviLieSubalgebra) :
    P.leviInclusion X = Submodule.inclusion P.splitPart_le (P.leviSplitProjection X) +
      P.zeroLeviInclusion hz (P.leviZeroProjection hz X) := by
  apply Subtype.ext
  change (X : 𝔸) = P.splitProj X + ((X : 𝔸) - P.splitProj X)
  abel

theorem leviZeroProjection_zeroLevi (X : P.zeroLevi.lieAlgebra) :
    P.leviZeroProjection hz (P.zeroLeviToLevi hz X) = X := by
  apply Subtype.ext
  change (X : 𝔸) - P.splitProj X = (X : 𝔸)
  have h := congrArg Subtype.val (P.leviSplitProjection_zeroLevi hz X)
  change P.splitProj X = 0 at h
  rw [h, sub_zero]

theorem leviInclusion_range :
    LinearMap.range P.leviInclusion.toLinearMap =
      LinearMap.ker (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie) := by
  ext X
  rw [LinearMap.mem_ker, LieAlgebra.ad_apply]
  constructor
  · rintro ⟨Y, rfl⟩
    apply Subtype.ext
    change P.regular * (Y : 𝔸) - (Y : 𝔸) * P.regular = 0
    exact sub_eq_zero.mpr ((P.mem_leviLie.mp Y.prop).2 _ P.regular_mem).eq.symm
  · intro h
    have hc : P.regular * (X : 𝔸) = (X : 𝔸) * P.regular :=
      sub_eq_zero.mp (congrArg Subtype.val h)
    exact ⟨⟨X, P.mem_leviLie.mpr ⟨X.prop,
      fun H hH => (P.regular_spec X X.prop hc H hH).symm⟩⟩, rfl⟩

/-- The complex Levi inclusion. -/
def complexLeviInclusion :
    (ℂ ⊗[ℝ] P.leviLieSubalgebra) →ₗ⁅ℂ⁆ R.complexLieAlgebra :=
  baseChangeHom (K := ℂ) P.leviInclusion

theorem complexLeviInclusion_injective : Function.Injective P.complexLeviInclusion :=
  Module.Flat.lTensor_preserves_injective_linearMap P.leviInclusion.toLinearMap
    (fun _ _ h => Subtype.ext (congrArg (fun X : R.lieAlgebra => (X : 𝔸)) h))

theorem complexLeviInclusion_range :
    LinearMap.range P.complexLeviInclusion.toLinearMap =
      LinearMap.ker (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] P.regularLie)) := by
  change LinearMap.range (P.leviInclusion.toLinearMap.baseChange ℂ) = _
  rw [show LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] P.regularLie) =
    (LieAlgebra.ad ℝ R.lieAlgebra P.regularLie).baseChange ℂ from
      LinearMap.ext (HarishChandra.ad_one_tmul_apply P.regularLie),
    BaseChangeEigenvectors.ker_baseChange,
    BaseChangeEigenvectors.range_baseChange_eq P.leviInclusion_range]

end Langlands.RealReductive.ParabolicPair
