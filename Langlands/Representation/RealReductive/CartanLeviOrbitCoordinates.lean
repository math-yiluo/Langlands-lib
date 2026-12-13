import Langlands.Representation.RealReductive.CartanLeviQuotientMeasure
import Langlands.Representation.RealReductive.ParabolicNilradicalLangMap
import Langlands.Representation.RealReductive.WeylIntegrationStatement

/-!
# Cartan orbit functions in Levi, nilradical and compact coordinates
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.QuotientIntegration RealReductiveGroup _root_.Topology

universe u v

theorem continuous_centralizingOrbitFunction {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] {H : Subgroup Γ} {h : Γ} {f : Γ → ℂ} (hf : Continuous f) :
    Continuous (centralizingOrbitFunction H h f) := by
  by_cases hc : H ≤ Subgroup.centralizer {h}
  · rw [(leftQuotient_isOpenQuotientMap H).isQuotientMap.continuous_iff]
    have he : centralizingOrbitFunction H h f ∘ leftQuotientMap H =
        fun x => f (x⁻¹ * h * x) :=
      funext (centralizingOrbitFunction_mk hc f)
    rw [he]
    exact hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  · rw [centralizingOrbitFunction, dite_eq_right hc]
    change Continuous (fun _ : LeftQuotient H => (0 : ℂ))
    exact continuous_const

namespace ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "L₀" => P.leviGroup.zeroGroup
local notation "H" => R.cartanSubgroup 𝔥
local notation "T" => P.leviGroup.cartanSubgroup (P.leviCartan 𝔥)
local notation "ιN" => Subgroup.inclusion P.nilradicalSubgroup_le_zeroGroup
local notation "ιK" => Subgroup.inclusion R.maximalCompact_le_zeroGroup

private theorem commute_leviZeroInclusion_splitZeroExp (m : L₀) (Y : P.splitZeroPart) :
    Commute (P.leviZeroInclusion m) (P.splitZeroExp Y : R.zeroGroup) := by
  apply Subtype.ext
  exact congrArg (fun z : P.leviSubgroup => (z : G))
    (P.commute_splitPartExp (m : P.leviSubgroup) (Y : P.splitPart)).eq

include h𝔥 hSplit

/-- In the decomposition `H = T A₀`, centralization of `t exp Y` reduces to centralization
of `t` because the split component is central in the Levi group. -/
theorem cartanLevi_centralizer_iff (h : H) (t : T) (Y : P.splitZeroPart)
    (htY : ((P.leviZeroToSlice (t : L₀) * P.splitZeroExp Y : P.leviSlice) : R.zeroGroup) =
      (h : R.zeroGroup)) :
    H ≤ Subgroup.centralizer {(h : R.zeroGroup)} ↔ T ≤ Subgroup.centralizer {(t : L₀)} := by
  have hh : P.leviZeroInclusion (t : L₀) * (P.splitZeroExp Y : R.zeroGroup) =
      (h : R.zeroGroup) := htY
  constructor
  · intro hH s hs
    have hsh : Commute (P.leviZeroInclusion s) (h : R.zeroGroup) :=
      Subgroup.mem_centralizer_singleton_iff.mp
        (hH ((P.leviZeroInclusion_mem_cartanSubgroup_iff h𝔥 hSplit s).mpr hs))
    have hst : P.leviZeroInclusion s * P.leviZeroInclusion (t : L₀) =
        P.leviZeroInclusion (t : L₀) * P.leviZeroInclusion s := by
      apply mul_right_cancel (b := (P.splitZeroExp Y : R.zeroGroup))
      calc
        _ = P.leviZeroInclusion s * (h : R.zeroGroup) := by rw [mul_assoc, hh]
        _ = (h : R.zeroGroup) * P.leviZeroInclusion s := hsh.eq
        _ = _ := by
          rw [← hh, mul_assoc, ← (P.commute_leviZeroInclusion_splitZeroExp s Y).eq, ← mul_assoc]
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    exact Subtype.ext (Subtype.ext (congrArg (fun z : R.zeroGroup => (z : G)) hst))
  · intro hT s hs
    obtain ⟨⟨s', a⟩, hsa⟩ := (P.cartanLeviSplitEquiv h𝔥 hSplit).surjective (⟨s, hs⟩ : H)
    have hs' : P.leviZeroInclusion (s' : L₀) * P.splitSliceExp a = s :=
      congrArg (fun z : H => (z : R.zeroGroup)) hsa
    have hst : Commute (s' : L₀) (t : L₀) :=
      Subgroup.mem_centralizer_singleton_iff.mp (hT s'.2)
    have hah : Commute (P.splitSliceExp a) (h : R.zeroGroup) := by
      apply Subtype.ext
      exact congrArg (fun z : P.leviSubgroup => (z : G))
        (P.commute_splitPartExp
          (P.leviSliceToLevi ⟨h, P.mem_leviSlice_of_mem_cartanSubgroup hSplit h⟩)
          a.val.toAdd).symm.eq
    have hsh := (hst.map P.leviZeroInclusion).mul_right
      (P.commute_leviZeroInclusion_splitZeroExp (s' : L₀) Y)
    rw [hh] at hsh
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hs' ▸ (hsh.mul_left hah).eq)

/-- At `H m n k`, conjugation by `n` can be written as left translation by an inverted
nilradical Lang map, at the Levi parameter conjugated by `m`. -/
theorem centralizingOrbitFunction_cartanLeviQuotientMap
    (h : H) (t : T) (Y : P.splitZeroPart)
    (htY : ((P.leviZeroToSlice (t : L₀) * P.splitZeroExp Y : P.leviSlice) : R.zeroGroup) =
      (h : R.zeroGroup)) (f : R.zeroGroup → ℂ) (m : L₀)
    (n : P.nilradicalSubgroup) (k : R.maximalCompact) :
    let l : P.leviSubgroup := m
    let z := P.leviSliceToLevi (P.leviZeroToSlice (t : L₀) * P.splitZeroExp Y)
    let n' := (P.nilradicalLangMap (l⁻¹ * z⁻¹ * l) n⁻¹)⁻¹
    centralizingOrbitFunction H (h : R.zeroGroup) f
        (P.cartanLeviQuotientMap h𝔥 hSplit (leftQuotientMap T m, (n, k))) =
      centralizingOrbitFunction T (t : L₀)
        (fun a => f (ιK k⁻¹ * (ιN n' *
          ((P.leviZeroToSlice a * P.splitZeroExp Y : P.leviSlice) : R.zeroGroup)) *
          (ιK k⁻¹)⁻¹)) (leftQuotientMap T m) := by
  dsimp only
  have hcent := P.cartanLevi_centralizer_iff h𝔥 hSplit h t Y htY
  by_cases hc : H ≤ Subgroup.centralizer {(h : R.zeroGroup)}
  · have hcT := hcent.mp hc
    rw [P.cartanLeviQuotientMap_mk]
    simp only [leftQuotientMap_apply, centralizingOrbitFunction_mk hc, centralizingOrbitFunction_mk hcT]
    congr 1
    let l : P.leviSubgroup := m
    let z := P.leviSliceToLevi (P.leviZeroToSlice (t : L₀) * P.splitZeroExp Y)
    let n' := (P.nilradicalLangMap (l⁻¹ * z⁻¹ * l) n⁻¹)⁻¹
    let b := ((P.leviZeroToSlice (m⁻¹ * (t : L₀) * m) * P.splitZeroExp Y :
      P.leviSlice) : R.zeroGroup)
    have hh : P.leviZeroInclusion (t : L₀) * (P.splitZeroExp Y : R.zeroGroup) =
        (h : R.zeroGroup) := htY
    have hb : (P.leviZeroInclusion m)⁻¹ * (h : R.zeroGroup) * P.leviZeroInclusion m = b := by
      change _ = P.leviZeroInclusion (m⁻¹ * (t : L₀) * m) * (P.splitZeroExp Y : R.zeroGroup)
      simp only [map_mul, map_inv, ← hh]
      calc
        _ = (P.leviZeroInclusion m)⁻¹ * P.leviZeroInclusion (t : L₀) *
            ((P.splitZeroExp Y : R.zeroGroup) * P.leviZeroInclusion m) := by simp [mul_assoc]
        _ = _ := by rw [← (P.commute_leviZeroInclusion_splitZeroExp m Y).eq, ← mul_assoc]
    have hz : ((l⁻¹ * z⁻¹ * l : P.leviSubgroup) : G) = (b : G)⁻¹ := by
      rw [← hb]
      change (l : G)⁻¹ * (z : G)⁻¹ * (l : G) =
        ((l : G)⁻¹ * ((h : R.zeroGroup) : G) * (l : G))⁻¹
      rw [show (z : G) = ((h : R.zeroGroup) : G) from
        congrArg (fun x : R.zeroGroup => (x : G)) htY]
      group
    have hn : (ιN n)⁻¹ * b * ιN n = ιN n' * b := by
      apply Subtype.ext
      change (n : G)⁻¹ * (b : G) * n = (n' : G) * b
      simp only [n', Subgroup.coe_inv, coe_nilradicalLangMap, hz, inv_inv]
      group
    have hnk : P.nilradicalCompactMul (n, k) = ιN n * ιK k :=
      Subtype.ext (P.coe_nilradicalCompactMul (n, k))
    change (P.leviZeroInclusion m * P.nilradicalCompactMul (n, k))⁻¹ * (h : R.zeroGroup) *
      (P.leviZeroInclusion m * P.nilradicalCompactMul (n, k)) =
      ιK k⁻¹ * (ιN n' * b) * (ιK k⁻¹)⁻¹
    rw [hnk, map_inv, inv_inv, ← hn, ← hb]
    group
  · have hcT := mt hcent.mpr hc
    simp only [centralizingOrbitFunction, dite_eq_right hc, dite_eq_right hcT, Pi.zero_apply]

end ParabolicPair

end Langlands.RealReductive
