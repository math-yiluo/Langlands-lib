import Langlands.Endoscopy.LieGlobal.ParabolicEigenvalue
import Langlands.Endoscopy.LieGlobal.GradingProof
import Langlands.GroupScheme.Rational.StandardCocharacterProof
import Langlands.GroupScheme.Absolute.RegularCocharacterWeights
import Langlands.GroupScheme.Dynamic.LieProof
import Langlands.GroupScheme.Lie.CocharacterGrading

/-! # Applying the grading lemma to a standard cocharacter -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme
open scoped GroupScheme.Lie.FieldLie

universe u

set_option maxHeartbeats 1200000 in
theorem parabolicEigenvalue : ParabolicEigenvalueStatement.{u} := by
  intro k _ _ G _ _ hG X hX T i hi ν hν J hJ hp
  obtain ⟨α, hα, hαJ⟩ := Set.exists_of_ssubset hJ
  obtain ⟨ζ, hζ⟩ := (standardCocharacter k G hG T i hi ν hν J hJ.1).1
  let χ := CommGroupScheme.groupHom ζ ≫ i
  let H := Lie.cocharacterLieVector χ
  have hw (n : ℕ) :
      weightSpace χ (Gm.powerHom _ n) ≤ (LieAlgebra.ad k _ H).eigenspace (n : k) := by
    intro Z hZ
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H, Z⁆ = (n : k) • Z
    simpa only [Int.cast_natCast] using
      Lie.lie_cocharacterLieVector_of_mem_weightSpace χ n hZ
  have hnonneg : X ∈ ⨆ n : ℕ, (LieAlgebra.ad k _ H).eigenspace (n : k) := by
    apply (iSup_mono hw)
    exact (dynamicLie k G χ X.toMul).2.1.mp ((mem_standardParabolic i ν).mp hp ζ hζ)
  have hpos := hζ.2.2 α hα hαJ
  let m := (latticePairing T α ζ).toNat
  have hm : 0 < m := by unfold m; omega
  obtain ⟨Z, hZ, hne⟩ := (Submodule.ne_bot_iff _).mp (mem_relativeRoots.mp hα.1.1).2
  have hZ' : Z ∈ weightSpace χ (Gm.powerHom _ m) := by
    rw [show (m : ℤ) = latticePairing T α ζ from Int.toNat_of_nonneg hpos.le]
    exact weightSpace_le_weightSpace_cocharacter ζ i α hZ
  have he : (LieAlgebra.ad k _ H).HasEigenvalue (m : k) :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := Z) ⟨hw m hZ', hne⟩
  obtain ⟨Y, n, hxy, hn, hy⟩ := grading (k := k) H X hX.1 hnonneg ⟨m, hm, he⟩
  exact (Nat.cast_ne_zero.mpr hn.ne') (hX.2 Y hxy n hy)

end Langlands.Endoscopy.LieGlobal
