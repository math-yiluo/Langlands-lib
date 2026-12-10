import Langlands.Representation.RealReductive.IwasawaDecompositionProof
import Langlands.Representation.RealReductive.SphericalFunction
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! # Existence of Iwasawa coordinates -/

noncomputable section

open Langlands.Shimura
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]

private theorem regularTrace_mul_comm (x y : 𝔸) :
    regularTrace 𝔸 (x * y) = regularTrace 𝔸 (y * x) := by
  change LinearMap.trace ℝ 𝔸 (Algebra.lmul ℝ 𝔸 (x * y)) =
    LinearMap.trace ℝ 𝔸 (Algebra.lmul ℝ 𝔸 (y * x))
  rw [map_mul (Algebra.lmul ℝ 𝔸), map_mul (Algebra.lmul ℝ 𝔸), LinearMap.trace_mul_comm]

variable [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private theorem involutionTraceForm_mul_right (x y z : 𝔸) :
    involutionTraceForm R.dagger (x * y) z = involutionTraceForm R.dagger x (z * R.dagger y) := by
  simp only [involutionTraceForm_apply, R.dagger.apply_mul, R.dagger.apply_apply, mul_assoc]
  rw [regularTrace_mul_comm (R.dagger y) (R.dagger x * z), mul_assoc,
    regularTrace_mul_comm (R.dagger z) (x * y), mul_assoc,
    regularTrace_mul_comm x (y * R.dagger z), mul_assoc]

private theorem exists_restrictedRegular {a : LieSubalgebra ℝ R.lieAlgebra}
    (ha : R.IsMaximalAbelianSubspace a) : ∃ H : a, R.IsRestrictedRegular a H := by
  classical
  let B := involutionTraceForm R.dagger
  have hpos (X : R.lieAlgebra) (hX : X ≠ 0) : 0 < B (X : 𝔸) X :=
    involutionTraceForm_self_pos R.dagger_isPositive (fun h => hX (Subtype.ext h))
  let core : InnerProductSpace.Core ℝ R.lieAlgebra :=
    { inner := fun X Y => B (X : 𝔸) Y
      conj_inner_symm := fun X Y => involutionTraceForm_comm R.dagger Y X
      re_inner_nonneg := fun X => by
        by_cases hX : X = 0
        · subst X
          change 0 ≤ B 0 0
          simp
        · exact (hpos X hX).le
      add_left := fun X Y Z => by
        change B ((X : 𝔸) + Y) Z = B X Z + B Y Z
        rw [map_add, LinearMap.add_apply]
      smul_left := fun X Y r => by
        change B (r • (X : 𝔸)) Y = r * B X Y
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun X hX => by
        by_contra hX0
        exact (hpos X hX0).ne' hX }
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ R.lieAlgebra from inferInstance)
  let T : a →ₗ[ℝ] Module.End ℝ R.lieAlgebra :=
    (LieAlgebra.ad ℝ R.lieAlgebra).toLinearMap.comp a.toSubmodule.subtype
  have hs (X : a) : (T X).IsSymmetric := by
    intro Y Z
    change B ((X : 𝔸) * Y - Y * X) Z = B (Y : 𝔸) ((X : 𝔸) * Z - Z * X)
    have hX : R.dagger (X : 𝔸) = X := R.mem_pSpace.mp (ha.prop.1 X.property)
    simp only [map_sub, LinearMap.sub_apply, B]
    rw [involutionTraceForm_mul_left R.dagger (X : 𝔸) (Y : 𝔸) (Z : 𝔸),
      R.involutionTraceForm_mul_right (Y : 𝔸) (X : 𝔸) (Z : 𝔸), hX]
  have hcomm : Pairwise fun X Y => Commute (T X) (T Y) := by
    intro X Y _
    have hXY : ⁅(X : R.lieAlgebra), (Y : R.lieAlgebra)⁆ = 0 :=
      congrArg (fun Z : a => (Z : R.lieAlgebra)) (ha.prop.2.trivial X Y)
    change T X * T Y = T Y * T X
    apply sub_eq_zero.mp
    change ⁅LieAlgebra.ad ℝ R.lieAlgebra (X : R.lieAlgebra),
      LieAlgebra.ad ℝ R.lieAlgebra (Y : R.lieAlgebra)⁆ = 0
    rw [← LieHom.map_lie, hXY, map_zero]
  let E (χ : a → ℝ) : Submodule ℝ R.lieAlgebra := ⨅ X, (T X).eigenspace (χ X)
  have hspan : ⨆ χ, E χ = ⊤ := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hs hcomm
  have hIndependent : iSupIndep E :=
    (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hs).independent
  let weights : Set (a → ℝ) := {χ | E χ ≠ ⊥ ∧ χ ≠ 0}
  have hw : weights.Finite := (WellFoundedGT.finite_ne_bot_of_iSupIndep hIndependent).subset
    (fun _ h => h.1)
  let : Finite weights := hw
  have heigen {χ : a → ℝ} {Y : R.lieAlgebra} (hY : Y ∈ E χ) (X : a) :
      T X Y = χ X • Y :=
    Module.End.mem_eigenspace_iff.mp (iInf_le (fun Z : a => (T Z).eigenspace (χ Z)) X hY)
  choose Y hY hY0 using fun χ : weights => Submodule.exists_mem_ne_zero_of_ne_bot χ.property.1
  let Λ (χ : weights) : Module.Dual ℝ a :=
    { toFun := χ.val
      map_add' := fun X Z => smul_left_injective (R := ℝ) (hY0 χ) (by
        change χ.val (X + Z) • Y χ = (χ.val X + χ.val Z) • Y χ
        rw [add_smul, ← heigen (hY χ) X, ← heigen (hY χ) Z, ← heigen (hY χ) (X + Z),
          map_add, LinearMap.add_apply])
      map_smul' := fun t X => smul_left_injective (R := ℝ) (hY0 χ) (by
        change χ.val (t • X) • Y χ = (t * χ.val X) • Y χ
        rw [mul_smul, ← heigen (hY χ) X, ← heigen (hY χ) (t • X),
          map_smul, LinearMap.smul_apply]) }
  obtain ⟨H, hH⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists Λ
    (fun χ => Function.ne_iff.mp χ.property.2)
  have hrange (X : a) : LinearMap.range (T X) ≤ LinearMap.range (T H) := by
    suffices h : (⊤ : Submodule ℝ R.lieAlgebra) ≤ (LinearMap.range (T H)).comap (T X) by
      rintro _ ⟨Z, rfl⟩
      exact h (Submodule.mem_top (x := Z))
    rw [← hspan, iSup_le_iff]
    intro χ Z hZ
    change T X Z ∈ LinearMap.range (T H)
    by_cases hχ : χ = 0
    · subst χ
      simp only [heigen hZ X, Pi.zero_apply, zero_smul]
      exact Submodule.zero_mem _
    by_cases hE : E χ = ⊥
    · have hZ0 : Z = 0 := (Submodule.mem_bot ℝ).mp (hE ▸ hZ)
      simp only [hZ0, map_zero]
      exact Submodule.zero_mem _
    have hne : χ H ≠ 0 := hH ⟨χ, hE, hχ⟩
    refine ⟨(χ X / χ H) • Z, ?_⟩
    rw [map_smul, heigen hZ H, heigen hZ X, smul_smul, div_mul_cancel₀ _ hne]
  refine ⟨H, fun Z => ⟨?_, fun h => h H⟩⟩
  intro hZ X
  change T H Z = 0 at hZ
  change T X Z = 0
  obtain ⟨W, hW⟩ := hrange X (LinearMap.mem_range_self (T X) (T X Z))
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [hs X Z (T X Z), ← hW, ← hs H Z W, hZ, inner_zero_left]

/-- Every real reductive group admits Iwasawa coordinates for some choice of positive
restricted roots. -/
theorem nonempty_iwasawaCoordinates_of_jointEigenspaces : Nonempty R.IwasawaCoordinates := by
  obtain ⟨a, ha⟩ := exists_maximal_of_wellFoundedGT
    (fun a : LieSubalgebra ℝ R.lieAlgebra => a.toSubmodule ≤ R.pSpace ∧ IsLieAbelian a)
    ⟨⊥, bot_le, ⟨fun X Y => by
      have hX : X = 0 := Subtype.ext ((LieSubalgebra.mem_bot _).mp X.property)
      rw [hX, zero_lie]⟩⟩
  obtain ⟨H, hH⟩ := R.exists_restrictedRegular ha
  obtain ⟨⟨Φ, hΦ⟩, -⟩ := iwasawaDecomposition 𝔸 G R a ha H hH
  exact ⟨⟨a, ha, H, hH, Φ, hΦ⟩⟩

end Langlands.RealReductive.RealReductiveGroup
