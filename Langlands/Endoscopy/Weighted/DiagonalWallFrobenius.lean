import Langlands.Endoscopy.Weighted.DiagonalWallInertia
import Langlands.Endoscopy.Weighted.DiagonalLiftFrobenius

/-! # The canonical arithmetic Frobenius at a transverse wall -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

variable {D : BasedDatum}

namespace RootInduction.DiagonalModel.FiniteLift
universe u v
variable {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)
    (q : @Ideal (integralClosure (B.twist.P.rationalPatch true) U.T)
      (inferInstance : CommRing _).toCommSemiring.toSemiring) [q.IsMaximal]
    {i : D.I} (hi : U.SimpleWall q i)

local notation "W" => U.lift.descent.action
local notation "H" => chartDecomposition q Gal(U.T/F)

local notation "I₀" => q.inertia Gal(U.T/F)

local notation "c₀" => baseCard (B.twist.P.deckFixed true) q

omit [q.IsMaximal] in
theorem frob_unique_of_unramified (h : I₀ = ⊥) {g t : Gal(U.T/F)}
    (hg : IsChartFrob q c₀ g) (ht : IsChartFrob q c₀ t) : g = t := by
  have he := hg.mul_inv_mem ht
  rw [h, Subgroup.mem_bot] at he
  exact mul_inv_eq_one.mp he

theorem frob_eq_of_sign (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    {g t : H} (hg : IsChartFrob q c₀ g.val) (ht : IsChartFrob q c₀ t.val)
    (he : U.wallSign q hi g = U.wallSign q hi t) : g = t := by
  let s : I₀ := ⟨g.val * t.val⁻¹, hg.mul_inv_mem ht⟩
  have hs : s = 1 := by
    apply U.inertiaSign_injective q hi hW
    rw [map_one]
    change U.wallSign q hi (g * t⁻¹) = 1
    rw [map_mul, map_inv, he, mul_inv_cancel]
  exact Subtype.ext (mul_inv_eq_one.mp (congrArg Subtype.val hs))

variable {r : TameResultant B.k D.datum R.endoscopicDatum}
    (hs : Transverse.{u,v,u} B r x) (ht : B.twist.P.parameter true ∉ chartContraction q)
    (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))

include hi hs ht hW in
theorem exists_wallFrob : ∃ g : H, IsChartFrob q c₀ g.val ∧ (i ∈ S → U.wallSign q hi g = 1) := by
  by_cases hS : i ∈ S
  · let t := U.chartFrob q
    obtain ⟨s, he⟩ := (U.inertiaSign_bijective q hi hs ht hW hS).surjective
      (U.wallSign q hi t)⁻¹
    let a : H := ⟨s.val, inertia_le_chartDecomposition q _ s.property⟩
    refine ⟨a * t, (U.chartFrob_spec q).inertia_mul s.property, fun _ => ?_⟩
    change U.wallSign q hi a = _ at he
    rw [map_mul, he, inv_mul_cancel]
  · exact ⟨U.chartFrob q, U.chartFrob_spec q, fun h => (hS h).elim⟩

/-- Arithmetic Frobenius normalized to fix the vanishing root if it is endoscopic. -/
def wallFrob : H := (U.exists_wallFrob q hi hs ht hW).choose

theorem wallFrob_spec : IsChartFrob q c₀ (U.wallFrob q hi hs ht hW).val :=
  (U.exists_wallFrob q hi hs ht hW).choose_spec.1

theorem wallFrob_fixes (hS : i ∈ S) :
    W (U.wallFrob q hi hs ht hW).val (D.datum.root i) = D.datum.root i :=
  (U.wallSign_eq_one q hi _).mp ((U.exists_wallFrob q hi hs ht hW).choose_spec.2 hS)

theorem wallFrob_unique {g : Gal(U.T/F)} (hg : IsChartFrob q c₀ g)
    (hf : i ∈ S → W g (D.datum.root i) = D.datum.root i) :
    (U.wallFrob q hi hs ht hW).val = g := by
  by_cases hS : i ∈ S
  · have he : U.wallSign q hi (U.wallFrob q hi hs ht hW) = U.wallSign q hi ⟨g, hg.1⟩ :=
      ((U.exists_wallFrob q hi hs ht hW).choose_spec.2 hS).trans
        ((U.wallSign_eq_one q hi _).mpr (hf hS)).symm
    have hgt := U.frob_eq_of_sign q hi hW (g := U.wallFrob q hi hs ht hW) (t := ⟨g, hg.1⟩)
      (U.wallFrob_spec q hi hs ht hW) hg he
    exact congrArg Subtype.val hgt
  · exact U.frob_unique_of_unramified q ((U.base_inertia_iff_of_wall q hi hs ht hW).mpr hS)
      (U.wallFrob_spec q hi hs ht hW) hg

theorem wallFrob_eq_chartFrob (hS : i ∉ S) : U.wallFrob q hi hs ht hW = U.chartFrob q :=
  Subtype.ext (U.wallFrob_unique q hi hs ht hW (U.chartFrob_spec q) fun h => (hS h).elim)

theorem wallFrob_eq_of_wall {j : D.I} (hj : U.SimpleWall q j) :
    U.wallFrob q hi hs ht hW = U.wallFrob q hj hs ht hW := by
  apply Subtype.ext
  apply U.wallFrob_unique q hi hs ht hW (U.wallFrob_spec q hj hs ht hW)
  intro hS
  have hjS := (U.endoscopic_iff_of_wall q hj).mp ((U.endoscopic_iff_of_wall q hi).mpr hS)
  have hf := U.wallFrob_fixes q hj hs ht hW hjS
  rcases hj.1.2 i hi.1.1 with he | he
  · rw [he, hf]
  · rw [he, map_neg, hf]

end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
