import Langlands.Algebra.CentralLieProjection
import Langlands.Algebra.HarishChandra.LeviComponentFacts
import Langlands.Representation.RealReductive.ParabolicCartanComparison

/-! # Specializing the split center in a Verma congruence -/

set_option autoImplicit false

noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Algebra.LieCentralRadical
open scoped TensorProduct

universe u v

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {T : LieSubalgebra ℝ P.zeroLevi.lieAlgebra} {H : LieSubalgebra ℝ R.lieAlgebra}
  (e : (P.splitPart × T) ≃ₗ[ℝ] H) (hz : ZeroLeviLieAlgebraStatement.{u, v})
  (he : ∀ (a : P.splitPart) (t : T), ((e (a, t) : R.lieAlgebra) : 𝔸) =
      (a : 𝔸) + ((t : P.zeroLevi.lieAlgebra) : 𝔸))

local notation "HC" => complexifiedLieSubalgebra H
local notation "L" => ℂ ⊗[ℝ] P.leviLieSubalgebra
local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private theorem splitLeviInclusion_bracket (a : P.splitPart) (x : L) :
    ⁅x, (1 : ℂ) ⊗ₜ[ℝ] P.splitLeviInclusion a⁆ = 0 := by
  have hr (y : P.leviLieSubalgebra) : ⁅y, P.splitLeviInclusion a⁆ = 0 := by
    apply Subtype.ext
    change (y : 𝔸) * (a : 𝔸) - (a : 𝔸) * (y : 𝔸) = 0
    exact sub_eq_zero.mpr ((P.mem_leviLie.mp y.prop).2 _ a.prop).eq
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    rw [LieAlgebra.ExtendScalars.bracket_tmul, hr, TensorProduct.tmul_zero]
  | add y z hy hz' => rw [add_lie, hy, hz', add_zero]

include he in
/-- Specialization of the split Levi center preserves a Verma congruence whenever the
Verma weight restricts to the specialization on the split factor. -/
theorem leviSpecialization_sub_mem_vermaIdeal (ν : P.ComplexDual)
    (Z : HC) (lam : HC →ₗ[ℂ] ℂ)
    (hlam : ∀ a : P.splitPart,
      lam (complexifiedLieSubalgebraEquiv H (1 ⊗ₜ[ℝ] e (a, 0))) = ν a + (P.rho a : ℂ))
    (x : U) :
    LieEnvelopingEquiv.map P.complexLeviInclusion x -
      LieEnvelopingEquiv.map (P.complexZeroLeviInclusion hz)
        (P.leviEvaluationProjection hz ν x) ∈ vermaIdeal HC Z lam := by
  let g (a : P.splitPart) : U :=
    ι ((1 : ℂ) ⊗ₜ[ℝ] P.splitLeviInclusion a) - algebraMap ℂ U (ν a + (P.rho a : ℂ))
  let S : Set U := {z | ∃ (a : P.splitPart) (y : U), z = g a * y}
  let J := Submodule.span ℂ S
  have hcomm (a : P.splitPart) (y : U) : y * g a = g a * y := by
    have hc := (Subalgebra.mem_center_iff.mp
      (LieCasimir.ι_mem_center_of_lie_eq_zero _ (P.splitLeviInclusion_bracket a))) y
    dsimp only [g]
    rw [mul_sub, sub_mul, hc, Algebra.commutes _ y]
  have hright {z : U} (hz' : z ∈ J) (y : U) : z * y ∈ J := by
    refine span_mul_mem_of_closed S (fun z hz' y => ?_) hz' y
    obtain ⟨a, y', rfl⟩ := hz'
    exact ⟨a, y' * y, mul_assoc _ _ _⟩
  have hleft {z : U} (hz' : z ∈ J) (y : U) : y * z ∈ J := by
    induction hz' using Submodule.span_induction with
    | mem z hz' =>
      obtain ⟨a, z, rfl⟩ := hz'
      exact Submodule.subset_span ⟨a, y * z, by rw [← mul_assoc, hcomm, mul_assoc]⟩
    | zero => rw [mul_zero]; exact J.zero_mem
    | add z z' _ _ hz₁ hz₂ => rw [mul_add]; exact J.add_mem hz₁ hz₂
    | smul c z _ hz' => rw [mul_smul_comm]; exact J.smul_mem c hz'
  let k := LieEnvelopingEquiv.map (baseChangeHom (K := ℂ) (P.zeroLeviToLevi hz))
  let θ := k.comp (P.leviEvaluationProjection hz ν)
  let delta : U →ₗ[ℂ] U := LinearMap.id - θ.toLinearMap
  have hgen (X : L) : delta (ι X) ∈ J := by
    induction X using TensorProduct.inductionOn with
    | add X X' hX hX' => rw [map_add, map_add]; exact J.add_mem hX hX'
    | tmul c X =>
      have hsmul : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsmul, map_smul, map_smul]
      apply J.smul_mem
      change ι ((1 : ℂ) ⊗ₜ[ℝ] X) -
        k (P.leviEvaluationProjection hz ν (ι ((1 : ℂ) ⊗ₜ[ℝ] X))) ∈ J
      have hX : X = P.splitLeviInclusion (P.leviSplitProjection X) +
          P.zeroLeviToLevi hz (P.leviZeroProjection hz X) := by
        apply Subtype.ext
        change (X : 𝔸) = P.splitProj X + ((X : 𝔸) - P.splitProj X)
        abel
      rw [P.leviEvaluationProjection_ι, map_add, k.commutes,
        show ∀ y, k (ι y) = ι (baseChangeHom (K := ℂ) (P.zeroLeviToLevi hz) y) from
          LieEnvelopingEquiv.map_generator _, baseChangeHom_tmul, baseChangeHom_tmul,
        P.leviEvaluationShift_tmul, one_smul]
      rw [congrArg (fun y : P.leviLieSubalgebra => ι ((1 : ℂ) ⊗ₜ[ℝ] y)) hX,
        TensorProduct.tmul_add, map_add]
      have hg : g (P.leviSplitProjection X) ∈ J :=
        Submodule.subset_span ⟨_, 1, (mul_one _).symm⟩
      convert hg using 1
      dsimp only [g]
      abel
  have hmem : delta x ∈ J := by
    have hx : x ∈ Algebra.adjoin ℂ (Set.range (ι : L → U)) := by
      rw [LieCasimir.enveloping_adjoin_range]
      trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨X, rfl⟩ := hx
      exact hgen X
    | algebraMap c =>
      change algebraMap ℂ U c - θ (algebraMap ℂ U c) ∈ J
      rw [θ.commutes, sub_self]
      exact J.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact J.add_mem hx hy
    | mul x y _ _ hx hy =>
      change x * y - θ (x * y) ∈ J
      rw [map_mul, show x * y - θ x * θ y = x * delta y + delta x * θ y by
        change x * y - θ x * θ y = x * (y - θ y) + (x - θ x) * θ y
        noncomm_ring]
      exact J.add_mem (hleft hy x) (hright hx (θ y))
  let f := LieEnvelopingEquiv.map P.complexLeviInclusion
  have hmap : f.comp k = LieEnvelopingEquiv.map (P.complexZeroLeviInclusion hz) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change f (k (ι X)) = LieEnvelopingEquiv.map (P.complexZeroLeviInclusion hz) (ι X)
    simp only [f, k, LieEnvelopingEquiv.map_generator, P.complexLeviInclusion_zeroLevi hz]
  have hcalc : f (delta x) = f x - LieEnvelopingEquiv.map (P.complexZeroLeviInclusion hz)
      (P.leviEvaluationProjection hz ν x) := by
    change f (x - θ x) = _
    rw [map_sub]
    exact congrArg (f x - ·) (DFunLike.congr_fun hmap (P.leviEvaluationProjection hz ν x))
  rw [← hcalc]
  generalize delta x = z at hmem ⊢
  induction hmem using Submodule.span_induction with
  | mem z hz' =>
    obtain ⟨a, y, rfl⟩ := hz'
    let h : HC := complexifiedLieSubalgebraEquiv H (1 ⊗ₜ[ℝ] e (a, 0))
    have hlie : P.complexLeviInclusion ((1 : ℂ) ⊗ₜ[ℝ] P.splitLeviInclusion a) =
        (h : R.complexLieAlgebra) := by
      rw [← P.complexLeviInclusion_cartanLeviInclusion e hz he h]
      congr 1
      simp only [h, P.cartanLeviInclusion_tmul, ZeroMemClass.coe_zero, map_zero, add_zero]
    rw [map_mul]
    have hg : f (g a) = ι (h : R.complexLieAlgebra) - algebraMap ℂ _ (lam h) := by
      dsimp only [g]
      rw [map_sub, f.commutes, hlam,
        show ∀ y, f (ι y) = ι (P.complexLeviInclusion y) from LieEnvelopingEquiv.map_generator _,
        hlie]
    rw [hg]
    exact cartan_mul_mem_vermaIdeal Z lam h (f y)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add z z' _ _ hz₁ hz₂ => rw [map_add]; exact Submodule.add_mem _ hz₁ hz₂
  | smul c z _ hz' => rw [map_smul]; exact Submodule.smul_mem _ c hz'

end Langlands.RealReductive.ParabolicPair
