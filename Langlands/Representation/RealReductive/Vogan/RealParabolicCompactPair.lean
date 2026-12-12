import Langlands.Representation.RealReductive.Vogan.RealParabolicLeviProjection
import Langlands.Representation.RealReductive.Vogan.CoinductionInStages
import Langlands.Representation.RealReductive.LanglandsDecompositionReduction

/-!
# Harish-Chandra pairs of a real parabolic

Use the maximal compact of the zero Levi as the compact group of the
parabolic and intermediate pairs. The inclusions into the ambient pair
are geometric for their tangent relations.
-/

open scoped TensorProduct
open Langlands.Algebra (complexifiedLieSubalgebraEquiv)
open Langlands.Algebra.LieCentralRadical
open Langlands.Archimedean

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "hz" => Langlands.RealReductive.zeroLeviLieAlgebra

/-- Inclusion of the real zero Levi algebra in the real parabolic. -/
def realParabolicZeroLeviInclusion : P.zeroLevi.lieAlgebra →ₗ⁅ℝ⁆ P.realParabolicLie :=
  P.realParabolicLeviInclusion.comp (P.zeroLeviToLevi hz)

/-- Inclusion of the complexified zero Levi algebra in the complexified real parabolic. -/
def complexParabolicZeroLeviInclusion :
    P.zeroLevi.complexLieAlgebra →ₗ⁅ℂ⁆ P.complexParabolicLie :=
  (complexifiedLieSubalgebraEquiv P.realParabolicLie).toLieHom.comp
    (baseChangeHom (K := ℂ) P.realParabolicZeroLeviInclusion)

@[simp]
theorem coe_complexParabolicZeroLeviInclusion_tmul (z : ℂ) (X : P.zeroLevi.lieAlgebra) :
    (P.complexParabolicZeroLeviInclusion (z ⊗ₜ[ℝ] X) : R.complexLieAlgebra) =
      z ⊗ₜ[ℝ] P.zeroLeviLieMap hz X := rfl

theorem zeroLeviCompactMap_mem_parabolic (k : P.zeroLevi.maximalCompact) :
    (P.zeroLeviCompactMap k : G) ∈ P.parabolicSubgroup :=
  P.leviSubgroup_le_parabolicSubgroup (k.val.prop.1)

private theorem parabolic_mem_adjoint (k : P.zeroLevi.maximalCompact)
    {X : R.complexLieAlgebra} (hX : X ∈ P.complexParabolicLie) :
    R.pairAdjoint (P.zeroLeviCompactMap k) X ∈ P.complexParabolicLie := by
  obtain ⟨Y, Z, rfl⟩ := (P.realParabolicLie.mem_complexification_iff _).mp hX
  rw [map_add, R.pairAdjoint_tmul, R.pairAdjoint_tmul]
  have h (U : P.realParabolicLie) :
      ((1 : ℂ) ⊗ₜ[ℝ] R.maximalCompactAdjoint (P.zeroLeviCompactMap k) (U : R.lieAlgebra) :
        R.complexLieAlgebra) ∈ P.complexParabolicLie := by
    apply P.one_tmul_mem_complexParabolicLie
    rw [R.coe_maximalCompactAdjoint, ← R.ad_apply]
    exact P.ad_mem_parabolicSubalgebra (P.zeroLeviCompactMap_mem_parabolic k) U.prop
  exact P.complexParabolicLie.add_mem (h Y)
    (by simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using
      P.complexParabolicLie.smul_mem Complex.I (h Z))

/-- The compact adjoint action of the zero Levi on the real parabolic. -/
def realParabolicAdjoint :
    Representation ℂ P.zeroLevi.maximalCompact P.complexParabolicLie :=
  Representation.subrepresentation (R.pairAdjoint.comp P.zeroLeviCompactMap)
    P.complexParabolicLie.toSubmodule
    (fun k _ hX => P.parabolic_mem_adjoint k hX)

theorem realParabolicAdjoint_zeroLeviInclusion (k : P.zeroLevi.maximalCompact)
    (X : P.zeroLevi.complexLieAlgebra) :
    P.realParabolicAdjoint k (P.complexParabolicZeroLeviInclusion X) =
      P.complexParabolicZeroLeviInclusion (P.zeroLevi.pairAdjoint k X) := by
  apply Subtype.ext
  change R.pairAdjoint (P.zeroLeviCompactMap k)
      ((P.complexParabolicZeroLeviInclusion X).val) =
    (P.complexParabolicZeroLeviInclusion (P.zeroLevi.pairAdjoint k X)).val
  induction X using TensorProduct.inductionOn with
  | tmul z X =>
    simp only [RealReductiveGroup.pairAdjoint_tmul, coe_complexParabolicZeroLeviInclusion_tmul]
    congr 1
  | add X Y hX hY =>
    simp only [map_add]
    change R.pairAdjoint (P.zeroLeviCompactMap k)
      ((P.complexParabolicZeroLeviInclusion X).val + (P.complexParabolicZeroLeviInclusion Y).val) =
      (P.complexParabolicZeroLeviInclusion (P.zeroLevi.pairAdjoint k X)).val +
        (P.complexParabolicZeroLeviInclusion (P.zeroLevi.pairAdjoint k Y)).val
    rw [map_add, hX, hY]

theorem complexParabolicZeroLeviInclusion_mem_compact {X : P.zeroLevi.complexLieAlgebra}
    (hX : X ∈ P.zeroLevi.kAlgebra) :
    (P.complexParabolicZeroLeviInclusion X : R.complexLieAlgebra) ∈ R.kAlgebra := by
  let j := P.complexParabolicLie.incl.comp P.complexParabolicZeroLeviInclusion
  have h : P.zeroLevi.kAlgebra.toSubmodule ≤ R.kAlgebra.toSubmodule.comap j.toLinearMap := by
    rw [RealReductiveGroup.kAlgebra_toSubmodule_eq_span, Submodule.span_le]
    rintro _ ⟨Y, hY, rfl⟩
    change (P.complexParabolicZeroLeviInclusion ((1 : ℂ) ⊗ₜ[ℝ] Y) :
      R.complexLieAlgebra) ∈ R.kAlgebra.toSubmodule
    rw [P.coe_complexParabolicZeroLeviInclusion_tmul, R.kAlgebra_toSubmodule]
    exact Submodule.tmul_mem_baseChange_of_mem _
      (R.mem_realKAlgebra.mpr (P.zeroLevi.mem_realKAlgebra.mp hY))
  exact h hX

theorem zeroLeviCompactMap_continuous : Continuous P.zeroLeviCompactMap :=
  (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem complexParabolicZeroLeviInclusion_tangent
    {γ : ℝ → P.zeroLevi.maximalCompact} {X : P.zeroLevi.complexLieAlgebra}
    (hX : P.zeroLevi.IsPairTangent γ X) :
    R.IsPairTangent (fun t => P.zeroLeviCompactMap (γ t))
      (P.complexParabolicZeroLeviInclusion X : R.complexLieAlgebra) := by
  obtain ⟨hOne, Y, rfl, hY⟩ := hX
  refine ⟨?_, P.zeroLeviLieMap hz Y, P.coe_complexParabolicZeroLeviInclusion_tmul 1 Y, hY⟩
  change P.zeroLeviCompactMap (γ 0) = 1
  rw [hOne, map_one]

/-- The pair \((\mathfrak p_\mathbb C,K_M)\) for a real parabolic. -/
def realParabolicPair : HarishChandraPair P.zeroLevi.maximalCompact P.complexParabolicLie where
  kAlgebra := P.zeroLevi.kAlgebra.map P.complexParabolicZeroLeviInclusion
  realForm := P.complexParabolicLie.incl ⁻¹' R.harishChandraPair.realForm
  ad := P.realParabolicAdjoint
  ad_lie k X Y := Subtype.ext (R.pairAdjoint_lie (P.zeroLeviCompactMap k) X Y)
  ad_mem_kAlgebra k _ hX := by
    obtain ⟨Y, hY, rfl⟩ := hX
    exact ⟨P.zeroLevi.pairAdjoint k Y, P.zeroLevi.pairAdjoint_mem_kAlgebra k hY,
      (P.realParabolicAdjoint_zeroLeviInclusion k Y).symm⟩
  IsTangent γ X := ∃ Y, P.zeroLevi.IsPairTangent γ Y ∧ P.complexParabolicZeroLeviInclusion Y = X

/-- The pair \((\mathfrak g_\mathbb C,K_M)\) between the two restrictions. -/
def realParabolicIntermediatePair :
    HarishChandraPair P.zeroLevi.maximalCompact R.complexLieAlgebra where
  kAlgebra := P.realParabolicPair.kAlgebra.map P.complexParabolicLie.incl
  realForm := R.harishChandraPair.realForm
  ad := R.pairAdjoint.comp P.zeroLeviCompactMap
  ad_lie k X Y := R.pairAdjoint_lie (P.zeroLeviCompactMap k) X Y
  ad_mem_kAlgebra k _ hX := by
    obtain ⟨Y, hY, rfl⟩ := hX
    exact ⟨P.realParabolicAdjoint k Y, P.realParabolicPair.ad_mem_kAlgebra k Y hY, rfl⟩
  IsTangent γ X := ∃ Y, P.realParabolicPair.IsTangent γ Y ∧ (Y : R.complexLieAlgebra) = X

/-- The Lie inclusion at fixed compact group. -/
def realParabolicCoinductionMap :
    P.realParabolicPair.RelativePairHom P.realParabolicIntermediatePair where
  groupHom := MonoidHom.id _
  lieHom := P.complexParabolicLie.incl
  map_kAlgebra X hX := ⟨X, hX, rfl⟩
  map_ad _ _ := rfl

/-- The compact inclusion at fixed ambient Lie algebra. -/
def realParabolicZuckermanMap :
    P.realParabolicIntermediatePair.RelativePairHom R.harishChandraPair where
  groupHom := P.zeroLeviCompactMap
  lieHom := LieHom.id
  map_kAlgebra _ hX := by
    obtain ⟨Y, ⟨Z, hZ, rfl⟩, rfl⟩ := hX
    exact P.complexParabolicZeroLeviInclusion_mem_compact hZ
  map_ad _ _ := rfl

theorem realParabolicCoinductionMap_isGeometric : P.realParabolicCoinductionMap.IsGeometric :=
  ⟨continuous_id, fun _ _ h => ⟨_, h, rfl⟩⟩

theorem realParabolicZuckermanMap_isGeometric : P.realParabolicZuckermanMap.IsGeometric := by
  refine ⟨P.zeroLeviCompactMap_continuous, ?_⟩
  rintro γ X ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
  exact P.complexParabolicZeroLeviInclusion_tangent hZ

/-- Inclusion of the real parabolic pair in the ambient Harish-Chandra pair. -/
def realParabolicPairInclusion : P.realParabolicPair.RelativePairHom R.harishChandraPair :=
  P.realParabolicZuckermanMap.comp P.realParabolicCoinductionMap

/-- Both maps factoring the inclusion of the real parabolic pair respect tangent curves. -/
def RealParabolicCompactPairStatement : Prop :=
  P.realParabolicCoinductionMap.IsGeometric ∧ P.realParabolicZuckermanMap.IsGeometric

theorem realParabolicCompactPair : P.RealParabolicCompactPairStatement :=
  ⟨P.realParabolicCoinductionMap_isGeometric, P.realParabolicZuckermanMap_isGeometric⟩

#check RealParabolicCompactPairStatement

end Langlands.RealReductive.ParabolicPair
