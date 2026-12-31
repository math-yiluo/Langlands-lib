import Langlands.Endoscopy.Generic.StableKernel
import Langlands.Endoscopy.LieTrace.ComparisonReductionProof
import Langlands.Endoscopy.LieKernel.WeilProof

/-! # Comparing against a single reverse fibre -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances

universe u
namespace StableKernel
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
  {x y z : Space H}

private theorem trans (h : y ∈ LieKernel.stable H K x) (k : z ∈ LieKernel.stable H K y) :
    z ∈ LieKernel.stable H K x := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨a,ha⟩ := k
  exact ⟨a * g, by rw [map_mul, Module.End.mul_apply, hg, ha]⟩

private theorem symm (h : y ∈ LieKernel.stable H K x) : x ∈ LieKernel.stable H K y := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g⁻¹, ?_⟩
  rw [← hg, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

private theorem unitFactor (h : y ∈ LieKernel.stable H K x) :
    (identityLieData K H).Δ x y = 1 := by simp [identityLieData, h]

end StableKernel

set_option maxHeartbeats 1200000 in
theorem stableKernel : StableKernelStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ H _ _ ψ Q hc y hy Y w v hw hv hvw
  let D := identityLieData K H
  have hrow : y ∈ D.rows := hy
  obtain ⟨⟨R⟩, h⟩ := hc y hrow w hw
  have heq : {a | D.image a v} = {a | D.image a w} := by
    apply Set.ext
    intro a
    change v ∈ LieKernel.stable H K a ↔ w ∈ LieKernel.stable H K a
    exact ⟨fun h => StableKernel.trans h (StableKernel.symm hvw),
      fun h => StableKernel.trans h hvw⟩
  let Z : Orbits H {a | D.image a v} := ⟨R.Z.n, R.Z.point, by rw [heq]; exact R.Z.reps⟩
  have e₁ := h ⟨Y, Y, R.Z, R.classes⟩
  have e₂ := (hc y hrow v hv).2 ⟨Y, Y, Z, R.classes⟩
  have hy' (j : Fin Y.n) := StableKernel.unitFactor (K := K) (Y.reps.mem j)
  have hw' (j : Fin R.Z.n) : (identityLieData K H).Δ (R.Z.point j) w = 1 :=
    StableKernel.unitFactor (K := K) (x := R.Z.point j) (y := w) (R.Z.reps.mem j)
  have hv' (j : Fin R.Z.n) : (identityLieData K H).Δ (R.Z.point j) v = 1 :=
    StableKernel.unitFactor (K := K) (x := R.Z.point j) (y := v) (Z.reps.mem j)
  simp only [OrdinaryAt, Z, hy', hw', hv', one_mul] at e₁ e₂
  exact mul_left_cancel₀ (ComparisonReduction.gamma_ne weil Q) (e₂.trans e₁.symm)

end Langlands.Endoscopy.Generic
