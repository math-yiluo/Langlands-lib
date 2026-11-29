import Langlands.Global.RankinSelberg.RealStandardClosedImageReduction
import Langlands.Global.RankinSelberg.RealStandardClosedReverse
import Langlands.Representation.Archimedean.RealLanglandsQuotientProof
import Langlands.Representation.Archimedean.RealStandardIrreducibleCriterionProof

/-! # Closed standard images from closed reverse intertwiners -/

noncomputable section

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

attribute [local instance 100] LieRing.ofAssociativeRing

universe uV

private local instance (n : ℕ) (ds : List RealBlock) : NormedAddCommGroup (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedAddCommGroup

private local instance (n : ℕ) (ds : List RealBlock) : NormedSpace ℂ (Carrier n ds) :=
  (closureSubmodule (n := n) ds).normedSpace

local notation:max "Vstd" n:max ds:max =>
  kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)
local notation:max "Dstd" rank:max ds:max =>
  DerivativeSmoothVectors (matrixModel ℝ rank) (representation (n := rank) ds)

/-- A closed nonzero reverse intertwiner for a fixed standard list at rank `r + 1`. -/
def RealStandardClosedReverseFor (r : ℕ) (ds : List RealBlock) : Prop :=
  ∃ (A : Vstd (r + 1) ds →ₗ[ℂ] Vstd (r + 1) ds.reverse)
      (T : Dstd (r + 1) ds →L[ℂ] Dstd (r + 1) ds.reverse),
      A ≠ 0 ∧ IsRealStandardIntertwiner (r + 1) (realStandardRep (r + 1) ds.reverse)
        (realStandardLie (r + 1) ds.reverse) ds A ∧
      IsClosed (Set.range T) ∧ ∀ v,
        T (compactFiniteEquiv (n := r + 1) ds v).val =
          (compactFiniteEquiv (n := r + 1) ds.reverse (A v)).val

/-- Closed nonzero reverse intertwiners for all Langlands-ordered lists at rank `r + 1`. -/
def RealStandardClosedReverseAt (r : ℕ) : Prop :=
  ∀ ds : List RealBlock, realRank ds = r + 1 → Langlands.Archimedean.IsRealLanglandsOrdered ds →
    RealStandardClosedReverseFor r ds

/-- A nonzero closed smooth reverse intertwiner presents the irreducible quotient of
the chosen Langlands-ordered source. -/
def RealStandardClosedReverseReductionStatement : Prop :=
  RealStandardClosedReverseStatement → RealStandardClosedImageStatement.{uV}

theorem realStandardClosedImageFor_of_closedReverseFor (r : ℕ) (ds : List RealBlock)
    (hrank : realRank ds = r + 1) (hord : Langlands.Archimedean.IsRealLanglandsOrdered ds)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.unitaryGroup (Fin (r + 1)) ℝ) V}
    {π : (ℂ ⊗[ℝ] Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hirr : IsIrreducibleGKModule ρ π) (q : Vstd (r + 1) ds →ₗ[ℂ] V) (hq₀ : q ≠ 0)
    (hq : IsRealStandardIntertwiner (r + 1) ρ π ds q) (h : RealStandardClosedReverseFor r ds) :
    RealStandardClosedImageFor r ρ π := by
  let n := r + 1
  have hqs := hq.surjective hirr hq₀
  obtain ⟨A, T, hA₀, hA, hTc, hT⟩ := h
  have hreverse := realReverseIntertwinerKernelReduction realLeviChartIntegrable
    realLeviParabolicIntegration realTemperedStandardIrreducible
  have hker : LinearMap.ker A = LinearMap.ker q :=
    eq_ker_of_largest_proper hq.map_realStandardRep hq.map_realStandardLie hirr hq₀
      (isGKSubmodule_ker_of_intertwine hA.map_realStandardRep hA.map_realStandardLie)
      (fun htop => hA₀ (LinearMap.ker_eq_top.mp htop))
      (fun W hW hWproper => hreverse n ds A W hrank hord hA hW hWproper)
  let Q := q.quotKerEquivOfSurjective hqs
  let B := ((LinearMap.ker q).liftQ A hker.ge).comp Q.symm.toLinearMap
  have hBq (v : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)) : B (q v) = A v := by
    have he : Q.symm (q v) = Submodule.Quotient.mk v := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    simp only [B, LinearMap.comp_apply, LinearEquiv.coe_coe, he, Submodule.liftQ_apply]
  have hBi : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨v, rfl⟩ := hqs y
    rw [LinearMap.mem_ker, hBq] at hy
    simpa only [Submodule.mem_bot, ← LinearMap.mem_ker, hker] using hy
  have hBrank := (realRank_perm (List.reverse_perm ds)).trans hrank
  refine ⟨ds, ds.reverse, q, B, hrank, hBrank, hqs, hBi, hq, ⟨?_, ?_⟩,
    T, hTc, fun v => ?_⟩
  · intro k v
    obtain ⟨x, rfl⟩ := hqs v
    let κ : Matrix.unitaryGroup (Fin n) ℝ := ⟨(k.val : Matrix (Fin n) (Fin n) ℝ), k.prop⟩
    have hk : Unitary.toUnits κ = k.val := Units.ext rfl
    change (B (ρ κ (q x))).val = Whittaker.rightTranslation ℂ _ k.val (B (q x)).val
    rw [← hq.map_realStandardRep, hBq, hBq, hA.map_realStandardRep, realStandardRep_apply_coe, hk]
  · intro X v
    obtain ⟨x, rfl⟩ := hqs v
    change (B (π (1 ⊗ₜ[ℝ] X) (q x))).val = rightDerivative (matrixModel ℝ n) X (B (q x)).val
    rw [← hq.map_realStandardLie, hBq, hBq, hA.map_realStandardLie,
      realStandardLie_one_tmul_apply_coe]
  · rw [hBq, hT]

theorem realStandardClosedImageAt_of_closedReverseAt (r : ℕ) (h : RealStandardClosedReverseAt r) :
    RealStandardClosedImageAt.{uV} r := by
  intro V _ _ ρ π hGK hirr hadm
  obtain ⟨ds, hd, ho, q, hq₀, hq⟩ := realLanglandsQuotient (r + 1) V ρ π hGK hirr hadm
  exact realStandardClosedImageFor_of_closedReverseFor r ds hd ho hirr q hq₀ hq (h ds hd ho)

theorem realStandardClosedReverseReduction : RealStandardClosedReverseReductionStatement.{uV} :=
  fun h r => realStandardClosedImageAt_of_closedReverseAt r (h r)

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
