import Langlands.Algebra.HarishChandra.ScalarShiftComplexification
import Langlands.Representation.RealReductive.ParabolicCenterProjection
import Langlands.Representation.RealReductive.ParabolicLeviEvaluation

/-! # The trace of the Levi action on the nilradical -/

set_option autoImplicit false

noncomputable section

open LieAlgebra Module
open Langlands.Algebra.HarishChandra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem nilradical_eq_biSup :
    P.nilradical = ⨆ β ∈ P.positiveRoots_finite.toFinset, P.rootSpace β := by
  simp only [nilradical, Set.Finite.mem_toFinset]

private theorem adOp_mapsTo_nilradical (X : P.leviLieSubalgebra) :
    Set.MapsTo (adOp (X : 𝔸)) P.nilradical P.nilradical := by
  have hX : (X : 𝔸) ∈ P.rootSpace 0 := by
    obtain ⟨hl, hc⟩ := P.mem_leviLie.mp X.prop
    refine P.mem_rootSpace.mpr ⟨hl, fun H => ?_⟩
    rw [LinearMap.zero_apply, zero_smul, sub_eq_zero]
    exact (hc H H.prop).eq.symm
  rw [P.nilradical_eq_biSup]
  exact P.adOp_mapsTo_biSup_rootSpace hX _ (fun β hβ _ => by rwa [zero_add])

/-- The real trace of the Levi action on the nilradical. -/
def leviNilradicalTrace : P.leviLieSubalgebra →ₗ[ℝ] ℝ where
  toFun X := LinearMap.trace ℝ P.nilradical ((adOp (X : 𝔸)).restrict (P.adOp_mapsTo_nilradical X))
  map_add' X Y := by
    rw [← map_add]
    congr 1
    apply LinearMap.ext
    intro Z
    apply Subtype.ext
    change adOp ((X : 𝔸) + Y) Z = adOp (X : 𝔸) Z + adOp (Y : 𝔸) Z
    simp only [adOp_apply, add_mul, mul_add]
    abel
  map_smul' c X := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    apply LinearMap.ext
    intro Z
    apply Subtype.ext
    change adOp (c • (X : 𝔸)) Z = c • adOp (X : 𝔸) Z
    rw [adOp_smul, LinearMap.smul_apply]

private theorem leviNilradicalTrace_split (a : P.splitPart) :
    P.leviNilradicalTrace (P.splitLeviInclusion a) = 2 * P.rho a := by
  obtain ⟨S, hS⟩ : ∃ S, S = P.positiveRoots_finite.toFinset := ⟨_, rfl⟩
  have hnil : P.nilradical = ⨆ β ∈ S, P.rootSpace β := hS ▸ P.nilradical_eq_biSup
  have hindep : iSupIndep fun β : S => P.rootSpace β :=
    P.iSupIndep_rootSpace.comp Subtype.val_injective
  have htr := LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup S hindep
    (fun β => P.adOp_mem_rootSpace_self (β := β) a) _ hnil
    (P.adOp_mapsTo_nilradical (P.splitLeviInclusion a))
  simp only [trace_adOp_restrict_rootSpace] at htr
  rw [P.rho_apply, ← hS, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  exact htr

private theorem leviNilradicalTrace_lie (X Y : P.leviLieSubalgebra) :
    P.leviNilradicalTrace ⁅X, Y⁆ = 0 := by
  let F := (adOp (X : 𝔸)).restrict (P.adOp_mapsTo_nilradical X)
  let J := (adOp (Y : 𝔸)).restrict (P.adOp_mapsTo_nilradical Y)
  have h : (adOp ((⁅X, Y⁆ : P.leviLieSubalgebra) : 𝔸)).restrict
      (P.adOp_mapsTo_nilradical ⁅X, Y⁆) = F * J - J * F := by
    apply LinearMap.ext
    intro Z
    apply Subtype.ext
    change adOp ((X : 𝔸) * Y - (Y : 𝔸) * X) (Z : 𝔸) =
      adOp (X : 𝔸) (adOp (Y : 𝔸) Z) - adOp (Y : 𝔸) (adOp (X : 𝔸) Z)
    rw [adOp_commutator, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply]
  change LinearMap.trace ℝ P.nilradical _ = _
  rw [h, map_sub, LinearMap.trace_mul_comm, sub_self]

private theorem leviNilradicalTrace_eq_zero_of_mem_leviBracket
    (X : P.leviLieSubalgebra) (hX : (X : 𝔸) ∈ P.leviBracket) :
    P.leviNilradicalTrace X = 0 := by
  have hle : P.leviBracket ≤
      (LinearMap.ker P.leviNilradicalTrace).map P.leviLieSubalgebra.incl.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨V, hV, W, hW, rfl⟩
    exact ⟨⁅(⟨V, hV⟩ : P.leviLieSubalgebra), ⟨W, hW⟩⁆,
      P.leviNilradicalTrace_lie ⟨V, hV⟩ ⟨W, hW⟩, rfl⟩
  obtain ⟨Y, hY, heq⟩ := hle hX
  obtain rfl : Y = X := Subtype.ext heq
  exact LinearMap.mem_ker.mp hY

private def daggerLevi (X : P.leviLieSubalgebra) : P.leviLieSubalgebra :=
  ⟨R.dagger X, P.dagger_mem_leviLie X.prop⟩

private theorem leviNilradicalTrace_dagger (X : P.leviLieSubalgebra) :
    P.leviNilradicalTrace (P.daggerLevi X) = P.leviNilradicalTrace X := by
  let B := (involutionTraceForm R.dagger).restrict P.nilradical
  have hB : B.Nondegenerate := by
    constructor <;> intro Z h <;> exact Subtype.ext (eq_zero_of_involutionTraceForm_self R (h Z))
  let e := B.toDual hB
  let F := (adOp (X : 𝔸)).restrict (P.adOp_mapsTo_nilradical X)
  let J := (adOp (P.daggerLevi X : 𝔸)).restrict (P.adOp_mapsTo_nilradical (P.daggerLevi X))
  have h : e.conj F = Module.Dual.transpose J := by
    apply LinearMap.ext
    intro w
    apply LinearMap.ext
    intro z
    change B (F (e.symm w)) z = w (J z)
    conv_rhs => rw [← e.apply_symm_apply w]
    change B (F (e.symm w)) z = B (e.symm w) (J z)
    change involutionTraceForm R.dagger (adOp (X : 𝔸) (e.symm w : P.nilradical)) z =
      involutionTraceForm R.dagger (e.symm w : P.nilradical) (adOp (R.dagger X) z)
    simp only [adOp_apply, map_sub, LinearMap.sub_apply]
    rw [involutionTraceForm_mul_left, involutionTraceForm_mul_right]
  change LinearMap.trace ℝ _ J = LinearMap.trace ℝ _ F
  rw [← LinearMap.trace_transpose' J, ← h, LinearMap.trace_conj']

/-- The Levi trace is twice the restricted-root half-sum of its split projection. -/
theorem leviNilradicalTrace_eq (X : P.leviLieSubalgebra) :
    P.leviNilradicalTrace X = 2 * P.rho (P.leviSplitProjection X) := by
  let Y := X - P.splitLeviInclusion (P.leviSplitProjection X)
  have hortho (a : 𝔸) (ha : a ∈ P.splitPart) :
      involutionTraceForm R.dagger Y a = 0 :=
    P.involutionTraceForm_sub_splitProj X ha
  have hfixed : R.dagger ((Y + P.daggerLevi Y : P.leviLieSubalgebra) : 𝔸) =
      ((Y + P.daggerLevi Y : P.leviLieSubalgebra) : 𝔸) := by
    change R.dagger.linear ((Y : 𝔸) + R.dagger Y) = (Y : 𝔸) + R.dagger Y
    rw [map_add]
    rw [R.dagger.apply_apply, add_comm]
  have horth (a : 𝔸) (ha : a ∈ P.splitPart) :
      involutionTraceForm R.dagger (Y + P.daggerLevi Y : P.leviLieSubalgebra) a = 0 := by
    change involutionTraceForm R.dagger ((Y : 𝔸) + R.dagger Y) a = 0
    rw [map_add, LinearMap.add_apply, hortho a ha]
    change 0 + involutionTraceForm R.dagger (R.dagger Y) a = 0
    rw [involutionTraceForm_dagger R, P.dagger_eq _ ha, hortho a ha, add_zero]
  have hzero := P.leviNilradicalTrace_eq_zero_of_mem_leviBracket (Y + P.daggerLevi Y)
    (P.mem_leviBracket_of_orthogonal (Y + P.daggerLevi Y).prop hfixed horth)
  rw [map_add, P.leviNilradicalTrace_dagger] at hzero
  dsimp only [Y] at hzero
  rw [map_sub, P.leviNilradicalTrace_split] at hzero
  linarith

private abbrev realNilradical := P.nilradical.comap R.lieAlgebra.incl.toLinearMap

private theorem nilradical_le_lieAlgebra : P.nilradical ≤ R.lieAlgebra.toSubmodule :=
  iSup₂_le fun _ _ _ h => (P.mem_rootSpace.mp h).1

private def realNilradicalEquiv : P.realNilradical ≃ₗ[ℝ] P.nilradical where
  toFun X := ⟨X.val, X.prop⟩
  invFun X := ⟨⟨X, P.nilradical_le_lieAlgebra X.prop⟩, X.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem ad_leviInclusion_mapsTo (X : P.leviLieSubalgebra) :
    Set.MapsTo (ad ℝ R.lieAlgebra (P.leviInclusion X)) P.realNilradical P.realNilradical :=
  fun _ h => P.adOp_mapsTo_nilradical X h

private theorem trace_restrict_leviInclusion (X : P.leviLieSubalgebra) :
    LinearMap.trace ℝ P.realNilradical
      ((ad ℝ R.lieAlgebra (P.leviInclusion X)).restrict (P.ad_leviInclusion_mapsTo X)) =
    P.leviNilradicalTrace X := by
  have h : P.realNilradicalEquiv.conj
      ((ad ℝ R.lieAlgebra (P.leviInclusion X)).restrict (P.ad_leviInclusion_mapsTo X)) =
      (adOp (X : 𝔸)).restrict (P.adOp_mapsTo_nilradical X) := by
    ext1 Z
    rfl
  change _ = LinearMap.trace ℝ _ _
  rw [← h, LinearMap.trace_conj']

/-- Twice the complexified parabolic half-sum is the trace of the complex Levi action
on the complex nilradical. -/
theorem two_mul_leviEvaluationShift_zero_eq_trace
    (Y : ℂ ⊗[ℝ] P.leviLieSubalgebra)
    (hY : Set.MapsTo (ad ℂ R.complexLieAlgebra (P.complexLeviInclusion Y))
      P.complexNilradical.toSubmodule P.complexNilradical.toSubmodule) :
    2 * P.leviEvaluationShift 0 Y =
      LinearMap.trace ℂ P.complexNilradical.toSubmodule
        ((ad ℂ R.complexLieAlgebra (P.complexLeviInclusion Y)).restrict hY) := by
  refine two_mul_linear_eq_trace P.leviInclusion P.realNilradical P.ad_leviInclusion_mapsTo
    ((0 + Complex.ofRealAm.toLinearMap.comp P.rho).comp P.leviSplitProjection) ?_
    P.complexNilradical.toSubmodule rfl Y hY
  intro X
  rw [P.trace_restrict_leviInclusion, P.leviNilradicalTrace_eq]
  simp
  rfl

end Langlands.RealReductive.ParabolicPair
