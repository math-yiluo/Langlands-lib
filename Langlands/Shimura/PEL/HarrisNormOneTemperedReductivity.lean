import Langlands.Algebra.LieCentralRadicalBaseChange
import Langlands.Shimura.PEL.HarrisNormOneTemperedComplexification
import Mathlib.Algebra.Lie.Semisimple.Lemmas

/-! # Reductivity of the norm-one tangent Lie algebra -/

noncomputable section

open NumberField Algebra NormedSpace LieAlgebra LieModule
open Langlands.Algebra.LieCentralRadical
open scoped Classical ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem end_hasCentralRadical (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : HasCentralRadical ℂ (Module.End ℂ V) := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨Subsingleton.elim _ _⟩
  have : LieModule.IsIrreducible ℂ (Module.End ℂ V) V := by
    apply LieModule.IsIrreducible.mk
    intro N hN
    have : Nontrivial N := (LieSubmodule.nontrivial_iff_ne_bot ℂ (Module.End ℂ V) V).mpr hN
    obtain ⟨v, hv⟩ := exists_ne (0 : N)
    have hv' : (v : V) ≠ 0 := fun h => hv (Subtype.ext h)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hv'
    apply top_unique
    intro w _
    have hw : ⁅(φ.smulRight w : Module.End ℂ V), (v : V)⁆ ∈ N := N.lie_mem v.property
    simpa only [Module.End.lie_apply, LinearMap.smulRight_apply, hφ, one_smul] using hw
  exact (hasCentralRadical_and_of_isIrreducible_of_isFaithful ℂ (Module.End ℂ V) V).1

private theorem matrixProduct_hasCentralRadical (ι : Type*) [Finite ι] (m : ℕ) :
    HasCentralRadical ℂ (ι → Matrix (Fin m) (Fin m) ℂ) := by
  let M := Matrix (Fin m) (Fin m) ℂ
  let S := ι → M
  have : HasCentralRadical ℂ (Module.End ℂ (Fin m → ℂ)) :=
    end_hasCentralRadical (Fin m → ℂ)
  have : HasCentralRadical ℂ M :=
    hasCentralRadical_of_lieEquiv Matrix.toLinAlgEquiv'.symm.toLieEquiv
  apply hasCentralRadical_of_radical_le
  intro X hX
  rw [mem_maxTrivSubmodule]
  intro Y
  funext i
  let f : S →ₗ⁅ℂ⁆ M := (Pi.evalAlgHom ℂ (fun _ : ι => M) i).toLieHom
  have hf : Function.Surjective f := fun T => ⟨fun _ => T, rfl⟩
  have hfsolv : IsSolvable ((radical ℂ S).map f) := by
    obtain ⟨k, hk⟩ := IsSolvable.solvable ℂ (radical ℂ S)
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
    apply IsSolvable.mk (R := ℂ) (k := k)
    rw [LieIdeal.derivedSeries_eq_bot_iff, ← map_derivedSeriesOfIdeal f hf, hk,
      LieIdeal.map_eq_bot_iff]
    exact bot_le
  have hfi : f X ∈ radical ℂ M :=
    (LieIdeal.solvable_iff_le_radical ℂ M _).mp hfsolv (LieIdeal.mem_map hX)
  rw [HasCentralRadical.radical_eq_center, mem_maxTrivSubmodule] at hfi
  exact hfi (f Y)

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "𝔤" => GroupLieAlgebra I₁ G₁

private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
private local instance : LieGroup I₁ ∞ G₁ := normOneLieGroup D C
private local instance : LieGroup I₁ (minSmoothness ℝ 3) G₁ := LieGroup.of_le (n := ∞) (by simp)
private local instance : CompleteSpace ↥𝔧 := FiniteDimensional.complete ℝ _

/-- The solvable radical of the tangent Lie algebra is its centre. -/
theorem normOneTangent_radical_eq_center :
    radical ℝ 𝔤 = center ℝ 𝔤 := by
  let S := ℂ ⊗[ℝ] 𝔤
  have : FiniteDimensional ℝ 𝔤 := inferInstanceAs (FiniteDimensional ℝ ↥𝔧)
  have : FiniteDimensional ℂ S :=
    (normOneComplexTangentEquiv D C).toLinearEquiv.symm.finiteDimensional
  have : HasCentralRadical ℂ ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) :=
    matrixProduct_hasCentralRadical _ n
  have : HasCentralRadical ℂ S := hasCentralRadical_of_lieEquiv (normOneComplexTangentEquiv D C).symm
  have hsolv : IsSolvable ((radical ℝ 𝔤).baseChange ℂ) := by
    obtain ⟨k, hk⟩ := IsSolvable.solvable ℝ (radical ℝ 𝔤)
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hk
    apply IsSolvable.mk (R := ℂ) (k := k)
    rw [LieIdeal.derivedSeries_eq_bot_iff, derivedSeriesOfIdeal_baseChange, hk,
      LieSubmodule.baseChange_bot]
  have hle : (radical ℝ 𝔤).baseChange ℂ ≤ center ℂ S := by
    rw [← HasCentralRadical.radical_eq_center]
    exact (LieIdeal.solvable_iff_le_radical ℂ S _).mp hsolv
  refine le_antisymm ?_ (center_le_radical ℝ 𝔤)
  intro X hX
  rw [mem_maxTrivSubmodule]
  intro Y
  have hx : (1 : ℂ) ⊗ₜ[ℝ] X ∈ center ℂ S :=
    hle (LieSubmodule.tmul_mem_baseChange_of_mem 1 hX)
  rw [mem_maxTrivSubmodule] at hx
  have h := hx ((1 : ℂ) ⊗ₜ[ℝ] Y)
  rwa [LieAlgebra.ExtendScalars.bracket_tmul, one_mul,
    Module.FaithfullyFlat.one_tmul_eq_zero_iff] at h

end Langlands.Shimura.KottwitzReal
