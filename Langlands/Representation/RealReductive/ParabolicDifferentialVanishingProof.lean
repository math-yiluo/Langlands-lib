import Langlands.Representation.RealReductive.ParabolicDifferentialVanishingStatement
import Langlands.Representation.RealReductive.RealParabolicCenterProjectionFinite
import Langlands.Analysis.FiniteAlgebraDifferentialVanishingProof
import Langlands.Algebra.CentralLieProjection
import Langlands.Algebra.HarishChandra.SplitCartanVerma

/-! # Reduction of a parabolic differential system to the Levi center -/

set_option autoImplicit false

open Langlands.Algebra Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "Ug" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "Ul" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] P.leviLieSubalgebra)
local notation "ZL" => Subalgebra.center ℂ Ul

private theorem splitLeviGenerator_mem_center (H : P.splitPart) :
    ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] P.splitLeviInclusion H) ∈ ZL := by
  apply LieCasimir.ι_mem_center_of_lie_eq_zero
  intro x
  have hr (y : P.leviLieSubalgebra) : ⁅y, P.splitLeviInclusion H⁆ = 0 := by
    apply Subtype.ext
    change (y : 𝔸) * (H : 𝔸) - (H : 𝔸) * (y : 𝔸) = 0
    exact sub_eq_zero.mpr ((P.mem_leviLie.mp y.prop).2 _ H.prop).eq
  induction x using TensorProduct.inductionOn with
  | tmul c y => rw [LieAlgebra.ExtendScalars.bracket_tmul, hr, TensorProduct.tmul_zero]
  | add y z hy hz => rw [add_lie, hy, hz, add_zero]

private theorem kills_nilradical_ideal (L : Ug →ₗ[ℂ] (ℝ → ℂ))
    (hN : ∀ X : R.lieAlgebra, (X : 𝔸) ∈ P.nilradical →
      ∀ b : Ug, L (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) * b) = 0)
    {b : Ug} (hb : b ∈ generatorRightIdeal P.complexNilradical.toSubmodule) : L b = 0 := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨X, hX, a, rfl⟩ := hb
    rw [P.complexNilradical_toSubmodule, Submodule.baseChange_eq_span] at hX
    induction hX using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨Y, hY, rfl⟩ := hX
      exact hN Y hY a
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, add_mul, map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, smul_mul_assoc, map_smul, hx, smul_zero]
  | zero => rw [map_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

set_option maxHeartbeats 800000 in
/-- Transfer to the full Levi center and use the decaying differential system there. -/
theorem parabolicDifferentialVanishing : ParabolicDifferentialVanishingStatement P := by
  intro I hI L hL hN H c hd hpos hneg
  obtain ⟨p, hp, hproj⟩ := P.realParabolicCenterProjectionFinite
  let j : ZL →ₐ[ℂ] Ug := (LieEnvelopingEquiv.map P.complexLeviInclusion).comp (ZL).val
  have hk (a : R.envelopingCenter) (ha : a ∈ I) (b : Ug) : L (j (p a) * b) = 0 := by
    have h := P.kills_nilradical_ideal L hN (generatorRightIdeal_mul_mem _ (hproj a) b)
    rw [sub_mul, map_sub, hL a ha b, zero_sub, neg_eq_zero] at h
    exact h
  let z : ZL := ⟨_, P.splitLeviGenerator_mem_center H⟩
  have hj : j z = ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] P.splitLieMap H) := by
    change LieEnvelopingEquiv.map P.complexLeviInclusion
      (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] P.splitLeviInclusion H)) = _
    rw [LieEnvelopingEquiv.map_generator, complexLeviInclusion, LieCentralRadical.baseChangeHom_tmul]
    rfl
  apply LinearMap.ext
  intro b
  let T : ZL →ₗ[ℂ] (ℝ → ℂ) := L.comp ((LinearMap.mulRight ℂ b).comp j.toLinearMap)
  have hT (a : R.envelopingCenter) (ha : a ∈ I) (x : ZL) : T (p a * x) = 0 := by
    change L (j (p a * x) * b) = 0
    erw [map_mul j, mul_assoc, hk a ha]
  have hdT (x : ZL) (t : ℝ) : HasDerivAt (T x) (T ((z - c • 1) * x) t) t := by
    erw [sub_mul z (c • (1 : ZL)) x, smul_mul_assoc, one_mul, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply]
    change HasDerivAt (L (j x * b)) (L (j (z * x) * b) t - c * L (j x * b) t) t
    erw [map_mul j, hj, mul_assoc]
    exact hd _ _
  have ht := Langlands.Analysis.finiteAlgebraDifferentialVanishing p hp I hI T hT
    (z - c • 1) hdT (fun _ => hpos _) (fun _ => hneg _)
  have h1 : L (j 1 * b) = 0 := LinearMap.congr_fun ht 1
  rwa [map_one j, one_mul] at h1

end Langlands.RealReductive.ParabolicPair
