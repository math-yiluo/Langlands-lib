import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# Spanning by parabolic root spaces

The split adjoint operators are commuting symmetric endomorphisms of the
Lie algebra. Their joint eigenspaces are the root spaces, including the zero
root space.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The root spaces for a parabolic split part, including the zero root
space, span the Lie algebra. -/
def ParabolicRootSpaceSpanStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ P : ParabolicPair R, (⨆ α : Module.Dual ℝ P.splitPart, P.rootSpace α) =
    R.lieAlgebra.toSubmodule

theorem parabolicRootSpaceSpan : ParabolicRootSpaceSpanStatement R := by
  intro P
  refine le_antisymm (iSup_le fun α X hX => (P.mem_rootSpace.mp hX).1) ?_
  let B := involutionTraceForm R.dagger
  have hPos (X : R.lieAlgebra) (hX : X ≠ 0) : 0 < B (X : 𝔸) X :=
    involutionTraceForm_self_pos R.dagger_isPositive (fun h => hX (Subtype.ext h))
  let core : InnerProductSpace.Core ℝ R.lieAlgebra :=
    { inner := fun X Y => B (X : 𝔸) Y
      conj_inner_symm := fun X Y => involutionTraceForm_comm R.dagger Y X
      re_inner_nonneg := fun X => by
        by_cases hX : X = 0
        · subst X
          change 0 ≤ B 0 0
          simp
        · exact (hPos X hX).le
      add_left := fun X Y Z => by
        change B ((X : 𝔸) + Y) Z = B X Z + B Y Z
        rw [map_add, LinearMap.add_apply]
      smul_left := fun X Y r => by
        change B (r • (X : 𝔸)) Y = r * B X Y
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun X hX => by
        by_contra h
        exact (hPos X h).ne' hX }
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ R.lieAlgebra from inferInstance)
  let T : P.splitPart →ₗ[ℝ] Module.End ℝ R.lieAlgebra :=
    (LieAlgebra.ad ℝ R.lieAlgebra).toLinearMap.comp (Submodule.inclusion P.splitPart_le)
  have hSym (H : P.splitPart) : (T H).IsSymmetric := by
    intro X Y
    change B ((H : 𝔸) * X - X * H) Y = B X ((H : 𝔸) * Y - Y * H)
    simp only [map_sub, LinearMap.sub_apply, B]
    rw [involutionTraceForm_mul_left, involutionTraceForm_mul_right, P.dagger_eq _ H.2]
  have hComm : Pairwise (fun H H' => Commute (T H) (T H')) := by
    intro H H' _
    refine LinearMap.ext fun X => Subtype.ext ?_
    exact congrArg (fun f : Module.End ℝ 𝔸 => f (X : 𝔸)) (P.commute_adOp_split H H').eq
  have hSpan := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hSym hComm
  have hLe : (⊤ : Submodule ℝ R.lieAlgebra) ≤
      (⨆ α : Module.Dual ℝ P.splitPart, P.rootSpace α).comap R.lieAlgebra.toSubmodule.subtype := by
    rw [← hSpan]
    refine iSup_le fun χ X hX => ?_
    by_cases hZero : X = 0
    · rw [hZero]
      exact Submodule.zero_mem _
    have hEig (H : P.splitPart) : T H X = χ H • X :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hX H)
    obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℝ hZero
    let α : Module.Dual ℝ P.splitPart := ℓ.comp ((LinearMap.applyₗ X).comp T)
    have hα (H : P.splitPart) : α H = χ H := by
      change ℓ (T H X) = χ H
      rw [hEig, map_smul, hℓ, smul_eq_mul, mul_one]
    have hRoot : (X : 𝔸) ∈ P.rootSpace α := P.mem_rootSpace.mpr ⟨X.2, fun H => by
      rw [hα]
      exact congrArg (fun Y : R.lieAlgebra => (Y : 𝔸)) (hEig H)⟩
    exact (le_iSup (fun β : Module.Dual ℝ P.splitPart => P.rootSpace β) α) hRoot
  intro X hX
  exact hLe (show (⟨X, hX⟩ : R.lieAlgebra) ∈ (⊤ : Submodule ℝ R.lieAlgebra) from Submodule.mem_top)

end Langlands.RealReductive
