import Langlands.Representation.RealReductive.ParabolicCentralAction
import Langlands.Representation.RealReductive.ParabolicLeviSpecialization
import Langlands.Representation.RealReductive.ParabolicRootComparison

/-! # The parameter of the specialized Levi central character -/

set_option autoImplicit false

noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra
open scoped TensorProduct

universe u v

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra} {H : LieSubalgebra ℝ R.lieAlgebra}
  (e : (P.splitPart × T) ≃ₗ[ℝ] H) (hz : ZeroLeviLieAlgebraStatement.{u, v})
  (he : ∀ (a : P.splitPart) (t : T), ((e (a, t) : R.lieAlgebra) : 𝔸) =
      (a : 𝔸) + ((t : P.zeroLevi.lieAlgebra) : 𝔸))

local notation "HC" => complexifiedLieSubalgebra H
local notation "TC" => complexifiedLieSubalgebra T
local notation "q" => P.cartanZeroLeviProjection e
local notation "i" => P.cartanZeroLeviInclusion e
local notation "l" => P.cartanLeviInclusion e hz
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "U₀" => UniversalEnvelopingAlgebra ℂ P.zeroLevi.complexLieAlgebra
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private theorem inductionParameter_add_shift (Λσ : TC →ₗ[ℂ] ℂ) (ν : P.ComplexDual) :
    P.inductionParameter e Λσ ν + (P.leviEvaluationShift 0).comp l =
      Λσ.comp q + (P.leviEvaluationShift ν).comp l := by
  ext h
  obtain ⟨x, rfl⟩ := (complexifiedLieSubalgebraEquiv H).surjective h
  induction x using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨⟨a, t⟩, rfl⟩ := e.surjective x
    rw [show c ⊗ₜ[ℝ] e (a, t) = c • ((1 : ℂ) ⊗ₜ[ℝ] e (a, t)) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    simp only [LieEquiv.coe_toLieHom, map_smul, LinearMap.add_apply, LinearMap.comp_apply, P.inductionParameter_apply,
      P.cartanZeroLeviProjection_tmul, P.cartanLeviInclusion_tmul, P.leviEvaluationShift_tmul,
      map_add, P.leviSplitProjection_splitLeviInclusion, P.leviSplitProjection_zeroLevi hz,
      add_zero, one_smul]
    congr 1
    change Λσ _ + ν a + (0 + (P.rho a : ℂ)) = Λσ _ + (ν a + (P.rho a : ℂ))
    rw [zero_add, add_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem leviEvaluationShift_cartanZeroLeviInclusion (ν : P.ComplexDual) (t : TC) :
    P.leviEvaluationShift ν (l (i t)) = 0 := by
  obtain ⟨x, rfl⟩ := (complexifiedLieSubalgebraEquiv T).surjective t
  induction x using TensorProduct.inductionOn with
  | tmul c t =>
    simp only [LieEquiv.coe_toLieHom, P.cartanZeroLeviInclusion_tmul, P.cartanLeviInclusion_tmul,
      P.leviEvaluationShift_tmul, map_zero, P.leviSplitProjection_zeroLevi hz, zero_add,
      Complex.ofReal_zero, smul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

include he in
/-- The parameter of the parabolic center projection followed by specialization
and evaluation at an inducing central character. -/
theorem isHarishChandraParameter_of_centerProjection
    (ν : P.ComplexDual) {Λσ : TC →ₗ[ℂ] ℂ}
    {χσ : P.zeroLevi.envelopingCenter →ₐ[ℂ] ℂ} (hχσ : IsHarishChandraParameter TC Λσ χσ)
    (B : WeightBasis HC)
    (p : R.envelopingCenter →ₐ[ℂ]
      Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] P.leviLieSubalgebra)))
    (hp : ∀ z : R.envelopingCenter,
      z.val - LieEnvelopingEquiv.map P.complexLeviInclusion (p z).val ∈
        generatorRightIdeal P.complexNilradical.toSubmodule) :
    IsHarishChandraParameter HC (P.inductionParameter e Λσ ν)
      ((χσ.comp (P.leviCenterSpecialization hz ν)).comp p) := by
  obtain ⟨C, Y, hY, hχ⟩ := hχσ
  obtain ⟨Z, hZ, hN, hpos, hrho⟩ := P.exists_cartanPositiveSystem e hz he B C Y hY
  let μ := Λσ + C.rho Y
  let lam := P.inductionParameter e Λσ ν + B.rho Z
  have hlam : lam = μ.comp q + (P.leviEvaluationShift ν).comp l := by
    change P.inductionParameter e Λσ ν + B.rho Z = _
    calc
      P.inductionParameter e Λσ ν + B.rho Z =
          (P.inductionParameter e Λσ ν + (P.leviEvaluationShift 0).comp l) +
            (C.rho Y).comp q := by rw [hrho]; abel
      _ = _ := by
        rw [P.inductionParameter_add_shift e hz Λσ ν, show μ = Λσ + C.rho Y from rfl,
          LinearMap.add_comp]
        abel
  have hsplit (a : P.splitPart) :
      lam (complexifiedLieSubalgebraEquiv H (1 ⊗ₜ[ℝ] e (a, 0))) = ν a + (P.rho a : ℂ) := by
    rw [hlam]
    simp only [LinearMap.add_apply, LinearMap.comp_apply, P.cartanZeroLeviProjection_tmul,
      TensorProduct.tmul_zero, map_zero, zero_add, P.cartanLeviInclusion_tmul,
      ZeroMemClass.coe_zero, add_zero, P.leviEvaluationShift_tmul,
      P.leviSplitProjection_splitLeviInclusion, one_smul]
  have hzero (t : TC) : lam (i t) = μ t := by
    rw [hlam, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      P.cartanZeroLeviProjection_inclusion, P.leviEvaluationShift_cartanZeroLeviInclusion e hz,
      add_zero]
  refine ⟨B, Z, hZ, fun z => ?_⟩
  let f := LieEnvelopingEquiv.map P.complexLeviInclusion
  let j := LieEnvelopingEquiv.map (P.complexZeroLeviInclusion hz)
  let J := vermaIdeal HC Z lam
  let y := (p z).val
  let z₀ := P.leviCenterSpecialization hz ν (p z)
  let s := χσ z₀
  have hproj : z.val - f y ∈ J := generatorRightIdeal_le_vermaIdeal Z lam hN (hp z)
  have hspec : f y - j z₀.val ∈ J := P.leviSpecialization_sub_mem_vermaIdeal e hz he ν Z lam hsplit y
  have hind : j (z₀.val - algebraMap ℂ U₀ s) ∈ J := by
    refine map_mem_of_mem_vermaIdeal Y μ j J (fun _ hx y => vermaIdeal_mul_mem Z lam hx y)
      (fun x hx => ?_) (fun t => ?_) (hχ z₀)
    · rw [show j (ι x) = ι (P.complexZeroLeviInclusion hz x) from LieEnvelopingEquiv.map_generator _ _,
        ← mul_one (ι (P.complexZeroLeviInclusion hz x))]
      exact positive_mul_mem_vermaIdeal Z lam (hpos x hx) 1
    · rw [map_sub, j.commutes, show j (ι (t : P.zeroLevi.complexLieAlgebra)) =
        ι (P.complexZeroLeviInclusion hz t) from LieEnvelopingEquiv.map_generator _ _,
        P.complexZeroLeviInclusion_cartan e hz t he, ← hzero t, ← mul_one (_ - _)]
      exact cartan_mul_mem_vermaIdeal Z lam (i t) 1
  change z.val - algebraMap ℂ U s ∈ J
  have heq : z.val - algebraMap ℂ U s =
      (z.val - f y) + (f y - j z₀.val) + j (z₀.val - algebraMap ℂ U₀ s) := by
    rw [map_sub, j.commutes]
    abel
  rw [heq]
  exact J.add_mem (J.add_mem hproj hspec) hind

end Langlands.RealReductive.ParabolicPair
