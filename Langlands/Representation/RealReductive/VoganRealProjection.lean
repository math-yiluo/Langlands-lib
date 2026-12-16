import Langlands.Representation.RealReductive.Vogan.RealParabolicInductionDerived

/-!
# Projection to the zero Levi and the normalized shift
-/

open scoped TensorProduct
open Langlands.Algebra (complexifiedLieSubalgebraEquiv)
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

noncomputable section
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "hz" => Langlands.RealReductive.zeroLeviLieAlgebra
local notation "e" => complexifiedLieSubalgebraEquiv P.realParabolicLie

/-- The projection along the split and nilradical directions. -/
def zeroProjectionLie : P.complexParabolicLie →ₗ⁅ℂ⁆ P.zeroLevi.complexLieAlgebra :=
  (Langlands.Algebra.LieCentralRadical.baseChangeHom (K := ℂ) (P.leviZeroProjection hz)).comp
    P.complexParabolicLeviProjection

/-- Extension of the normalized split exponent to the complexified parabolic. -/
def normalizedShift (ν : P.ComplexDual) : P.complexParabolicLie →ₗ[ℂ] ℂ :=
  (P.leviEvaluationShift ν).comp P.complexParabolicLeviProjection.toLinearMap

theorem zeroProjectionLie_inclusion (X : P.zeroLevi.complexLieAlgebra) :
    P.zeroProjectionLie (P.complexParabolicZeroLeviInclusion X) = X := by
  induction X using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | tmul c X =>
    change Langlands.Algebra.LieCentralRadical.baseChangeHom (K := ℂ) (P.leviZeroProjection hz)
      (P.complexParabolicLeviProjection (e (c ⊗ₜ[ℝ] P.realParabolicLeviInclusion
      (P.zeroLeviToLevi hz X)))) = _
    rw [P.complexParabolicLeviProjection_tmul,
      P.realParabolicLeviProjection_inclusion, Langlands.Algebra.LieCentralRadical.baseChangeHom_tmul,
      P.leviZeroProjection_zeroLevi]

theorem zeroProjectionLie_split (H : P.splitPart) :
    P.zeroProjectionLie (P.realParabolicSplitVector H) = 0 := by
  have hM : P.leviZeroProjection hz (P.splitLeviInclusion H) = 0 := by
    apply Subtype.ext
    change (H : 𝔸) - P.splitProj H = 0
    rw [P.splitProj_of_mem H.prop, sub_self]
  rw [zeroProjectionLie, LieHom.comp_apply, realParabolicSplitVector,
    P.complexParabolicLeviProjection_tmul, P.realParabolicLeviProjection_inclusion,
    Langlands.Algebra.LieCentralRadical.baseChangeHom_tmul, hM, TensorProduct.tmul_zero]

private theorem project_nil (X : R.lieAlgebra) (hX : (X : 𝔸) ∈ P.nilradical) :
    P.complexParabolicLeviProjection (P.realParabolicNilVector X hX) = 0 := by
  rw [realParabolicNilVector, P.complexParabolicLeviProjection_tmul,
    P.realParabolicLeviProjection_nil hX, TensorProduct.tmul_zero]

theorem zeroProjectionLie_nil (X : R.lieAlgebra) (hX : (X : 𝔸) ∈ P.nilradical) :
    P.zeroProjectionLie (P.realParabolicNilVector X hX) = 0 := by
  rw [zeroProjectionLie, LieHom.comp_apply, P.project_nil, map_zero]

variable (ν : P.ComplexDual)

theorem normalizedShift_inclusion (X : P.zeroLevi.complexLieAlgebra) :
    P.normalizedShift ν (P.complexParabolicZeroLeviInclusion X) = 0 := by
  induction X using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, hx, hy, zero_add]
  | tmul c X =>
    change P.leviEvaluationShift ν (P.complexParabolicLeviProjection
      (e (c ⊗ₜ[ℝ] P.realParabolicLeviInclusion (P.zeroLeviToLevi hz X)))) = _
    rw [P.complexParabolicLeviProjection_tmul, P.realParabolicLeviProjection_inclusion,
      P.leviEvaluationShift_tmul, P.leviSplitProjection_zeroLevi, map_zero, map_zero,
      Complex.ofReal_zero, zero_add, smul_zero]

theorem normalizedShift_split (H : P.splitPart) :
    P.normalizedShift ν (P.realParabolicSplitVector H) = ν H + (P.rho H : ℂ) := by
  have hA : P.leviSplitProjection (P.splitLeviInclusion H) = H :=
    Subtype.ext (P.splitProj_of_mem H.prop)
  change P.leviEvaluationShift ν (P.complexParabolicLeviProjection (P.realParabolicSplitVector H)) = _
  rw [realParabolicSplitVector, P.complexParabolicLeviProjection_tmul,
    P.realParabolicLeviProjection_inclusion, P.leviEvaluationShift_tmul, hA, one_smul]

theorem normalizedShift_nil (X : R.lieAlgebra) (hX : (X : 𝔸) ∈ P.nilradical) :
    P.normalizedShift ν (P.realParabolicNilVector X hX) = 0 := by
  change P.leviEvaluationShift ν (P.complexParabolicLeviProjection _) = _
  rw [P.project_nil, map_zero]

theorem normalizedShift_lie (X Y : P.complexParabolicLie) : P.normalizedShift ν ⁅X, Y⁆ = 0 := by
  change P.leviEvaluationShift ν (P.complexParabolicLeviProjection ⁅X, Y⁆) = _
  rw [LieHom.map_lie, P.leviEvaluationShift_lie]

private theorem ext_directions {V : Type*} [AddCommGroup V] [Module ℂ V]
    (A B : P.complexParabolicLie →ₗ[ℂ] V)
    (hm : ∀ Y, A (P.complexParabolicZeroLeviInclusion Y) = B (P.complexParabolicZeroLeviInclusion Y))
    (ha : ∀ H, A (P.realParabolicSplitVector H) = B (P.realParabolicSplitVector H))
    (hn : ∀ X hX, A (P.realParabolicNilVector X hX) = B (P.realParabolicNilVector X hX))
    (X : P.complexParabolicLie) : A X = B X := by
  suffices h : X ∈ LinearMap.ker (A - B) from sub_eq_zero.mp (LinearMap.mem_ker.mp h)
  exact P.complexParabolicLie_le_of_directions _
    (fun _ => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hm _)))
    (fun _ => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (ha _)))
    (fun _ _ => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hn _ _))) X

theorem zeroProjectionLie_ad (k : P.zeroLevi.maximalCompact) (X : P.complexParabolicLie) :
    P.zeroProjectionLie (P.realParabolicAdjoint k X) = P.zeroLevi.pairAdjoint k (P.zeroProjectionLie X) := by
  refine P.ext_directions (P.zeroProjectionLie.toLinearMap.comp (P.realParabolicAdjoint k))
    ((P.zeroLevi.pairAdjoint k).comp P.zeroProjectionLie.toLinearMap) ?_ ?_ ?_ X
  · intro Y
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, P.realParabolicAdjoint_zeroLeviInclusion,
      P.zeroProjectionLie_inclusion]
  · intro H
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, P.realParabolicAdjoint_split,
      P.zeroProjectionLie_split, map_zero]
  · intro Y hY
    obtain ⟨Z, hZ, h⟩ := P.realParabolicAdjoint_nil k Y hY
    simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, h, P.zeroProjectionLie_nil, map_zero]

theorem normalizedShift_ad (k : P.zeroLevi.maximalCompact) (X : P.complexParabolicLie) :
    P.normalizedShift ν (P.realParabolicAdjoint k X) = P.normalizedShift ν X := by
  refine P.ext_directions ((P.normalizedShift ν).comp (P.realParabolicAdjoint k))
    (P.normalizedShift ν) ?_ ?_ ?_ X
  · intro Y
    simp only [LinearMap.comp_apply, P.realParabolicAdjoint_zeroLeviInclusion,
      P.normalizedShift_inclusion]
  · intro H
    simp only [LinearMap.comp_apply, P.realParabolicAdjoint_split]
  · intro Y hY
    obtain ⟨Z, hZ, h⟩ := P.realParabolicAdjoint_nil k Y hY
    simp only [LinearMap.comp_apply, h, P.normalizedShift_nil]

/-- Projection of pairs, fixing the common compact group. -/
def zeroProjection : P.realParabolicPair.RelativePairHom P.zeroLevi.harishChandraPair where
  groupHom := MonoidHom.id _
  lieHom := P.zeroProjectionLie
  map_kAlgebra _ h := by
    obtain ⟨Y, hY, rfl⟩ := h
    change P.zeroProjectionLie (P.complexParabolicZeroLeviInclusion Y) ∈ P.zeroLevi.kAlgebra
    rw [P.zeroProjectionLie_inclusion]
    exact hY
  map_ad := P.zeroProjectionLie_ad

/-- Inclusion of the zero Levi as a section of the projection. -/
def zeroSection : P.zeroLevi.harishChandraPair.RelativePairHom P.realParabolicPair where
  groupHom := MonoidHom.id _
  lieHom := P.complexParabolicZeroLeviInclusion
  map_kAlgebra X h := ⟨X, h, rfl⟩
  map_ad k X := (P.realParabolicAdjoint_zeroLeviInclusion k X).symm

theorem zeroProjection_isGeometric : P.zeroProjection.IsGeometric := by
  refine ⟨continuous_id, ?_⟩
  rintro γ _ ⟨Y, hY, rfl⟩
  change P.zeroLevi.IsPairTangent γ (P.zeroProjectionLie (P.complexParabolicZeroLeviInclusion Y))
  rwa [P.zeroProjectionLie_inclusion]

theorem zeroSection_isGeometric : P.zeroSection.IsGeometric :=
  ⟨continuous_id, fun _ _ h => ⟨_, h, rfl⟩⟩

theorem realParabolicCoefficientLie_eq (W : ModuleRep.{v,u,w} P.zeroLevi.harishChandraPair)
    (X : P.complexParabolicLie) (x : W.Space) :
    P.realParabolicCoefficientLie W ν X x =
      W.lieAction (P.zeroProjectionLie X) x + P.normalizedShift ν X • x := by
  change UniversalEnvelopingAlgebra.lift ℂ W.lieAction
      (P.leviEvaluationProjection hz ν (UniversalEnvelopingAlgebra.ι ℂ
        (P.complexParabolicLeviProjection X))) x = _
  rw [P.leviEvaluationProjection_ι, map_add, UniversalEnvelopingAlgebra.lift_ι_apply, AlgHom.commutes,
    LinearMap.add_apply, Module.algebraMap_end_apply]
  rfl

end Langlands.RealReductive.ParabolicPair
