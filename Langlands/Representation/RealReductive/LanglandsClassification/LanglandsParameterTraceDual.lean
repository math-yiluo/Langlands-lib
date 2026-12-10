import Langlands.Representation.RealReductive.CentralSplitExponent

/-!
# Trace duals of Langlands parameters

The positive trace form on a split part represents each real linear form.
For a parameter in the open positive cone, its real part has a trace dual
which is strictly positive on every positive parabolic root.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Every real linear form on a parabolic split part has a trace dual. -/
theorem exists_isTraceDual_of_linearForm (P : ParabolicPair R)
    (α : Module.Dual ℝ P.splitPart) : ∃ H, P.IsTraceDual α H := by
  have hB : P.splitTraceForm.Nondegenerate := by
    apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro H hH
    by_contra hNe
    have hVal : (H : 𝔸) ≠ 0 := fun h => hNe (Subtype.ext h)
    exact (P.traceForm_self_pos_of_mem H.2 hVal).ne' (hH H)
  let e := P.splitTraceForm.toDual hB
  refine ⟨e.symm α, fun H => ?_⟩
  calc
    traceForm (e.symm α : 𝔸) (H : 𝔸) = e (e.symm α) H :=
      (LinearMap.BilinForm.toDual_def hB).symm
    _ = α H := LinearMap.congr_fun (e.apply_symm_apply α) H

/-- A parameter in the open positive cone has a real trace dual in the
open positive chamber. -/
def PositiveLanglandsParameterTraceDualStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (P : ParabolicPair R) (ν : P.ComplexDual), ν ∈ P.positiveConeTranslate 0 →
    ∃ a : P.splitPart, (∀ X : P.splitPart, traceForm (a : 𝔸) (X : 𝔸) = (ν X).re) ∧
      ∀ α ∈ P.positiveRoots, 0 < α a

theorem positiveLanglandsParameterTraceDual :
    PositiveLanglandsParameterTraceDualStatement R := by
  intro P ν hν
  let reν : Module.Dual ℝ P.splitPart :=
    Complex.reLm.comp (show P.splitPart →ₗ[ℝ] ℂ from ν)
  obtain ⟨a, ha⟩ := P.exists_isTraceDual_of_linearForm reν
  have hDual (X : P.splitPart) : traceForm (a : 𝔸) (X : 𝔸) = (ν X).re := ha X
  refine ⟨a, hDual, fun α hα => ?_⟩
  obtain ⟨H, hH⟩ := P.exists_isTraceDual_of_linearForm α
  have hPos := hν α hα H hH
  rw [← hDual H, traceForm_comm (a : 𝔸) (H : 𝔸), hH a] at hPos
  exact hPos

end Langlands.RealReductive.ParabolicPair
