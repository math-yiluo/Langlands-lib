import Langlands.Endoscopy.Weighted.DiagonalWallAction

/-! # The character of inertia on a transverse root pair -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

variable {D : BasedDatum}

open private Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.unit_in_residue from
  Langlands.Endoscopy.Weighted.DiagonalRootWall
open private Langlands.Endoscopy.Weighted.root_ne_negative from
  Langlands.Endoscopy.Weighted.DiagonalWallAction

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

theorem base_inertia_eq_bot_iff : I₀ = ⊥ ↔ q.inertia Gal(U.T/E) = ⊥ := by
  constructor
  · intro h
    apply eq_bot_iff.mpr
    intro τ hτ
    have he := (U.mem_base_inertia_iff q _).mpr ⟨τ, hτ, rfl⟩
    rw [h, Subgroup.mem_bot] at he
    exact Subgroup.mem_bot.mpr (AlgEquiv.restrictScalars_injective F he)
  · intro h
    apply eq_bot_iff.mpr
    intro g hg
    obtain ⟨τ, hτ, rfl⟩ := (U.mem_base_inertia_iff q g).mp hg
    rw [h, Subgroup.mem_bot] at hτ
    rw [hτ]
    exact Subgroup.mem_bot.mpr rfl

include hi in
theorem base_inertia_reflection (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    {g : Gal(U.T/F)} (hg : g ∈ I₀) (hn : g ≠ 1) : W g = D.datum.reflection i := by
  obtain ⟨τ, hτ, rfl⟩ := (U.mem_base_inertia_iff q g).mp hg
  have h := hi.1.stabilizer
    (Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel.unit_in_residue q hW)
    (Set.mem_univ i) (U.coverWeyl τ).val
    (leviWeyl_le S (U.coverWeyl τ).property) (U.inertia_fixes q hτ)
  refine h.resolve_left fun he => hn ?_
  have he' : τ = 1 := U.coverWeyl_injective (by rw [map_one]; exact Subtype.ext he)
  rw [he']
  rfl

/-- The restriction of the decomposition character to inertia over the quotient. -/
def inertiaSign : I₀ →* ℤˣ :=
  (U.wallSign q hi).comp (Subgroup.inclusion (inertia_le_chartDecomposition q Gal(U.T/F)))

theorem inertiaSign_injective (hW : IsUnit (Nat.card D.datum.weylGroup : B.k)) :
    Function.Injective (U.inertiaSign q hi) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  apply Subtype.ext
  change g.val = 1
  by_contra hn
  have hf := (U.wallSign_eq_one q hi ⟨g.val, inertia_le_chartDecomposition q _ g.property⟩).mp hg
  change W g.val (D.datum.root i) = D.datum.root i at hf
  rw [U.base_inertia_reflection q hi hW g.property hn, D.datum.reflection_apply_self] at hf
  exact Langlands.Endoscopy.Weighted.root_ne_negative i hf.symm

theorem inertiaSign_of_ne_one (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    {g : I₀} (hn : g ≠ 1) : U.inertiaSign q hi g = -1 := by
  refine (Int.units_eq_one_or _).resolve_left fun h => hn (U.inertiaSign_injective q hi hW ?_)
  rw [map_one, h]

variable {r : TameResultant B.k D.datum R.endoscopicDatum}

include hi in
theorem base_inertia_iff_of_wall (hs : Transverse.{u,v,u} B r x)
    (ht : B.twist.P.parameter true ∉ chartContraction q)
    (hW : IsUnit (Nat.card D.datum.weylGroup : B.k)) : I₀ = ⊥ ↔ i ∉ S := by
  rw [U.base_inertia_eq_bot_iff q, U.inertia_iff_of_wall q hs ht hW hi]

theorem inertiaSign_bijective (hs : Transverse.{u,v,u} B r x)
    (ht : B.twist.P.parameter true ∉ chartContraction q)
    (hW : IsUnit (Nat.card D.datum.weylGroup : B.k)) (hS : i ∈ S) :
    Function.Bijective (U.inertiaSign q hi) := by
  refine ⟨U.inertiaSign_injective q hi hW, ?_⟩
  intro ε
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨1, map_one _⟩
  obtain ⟨g, hg, hn⟩ := (Subgroup.bot_or_exists_ne_one (I₀)).resolve_left
    (fun h => (U.base_inertia_iff_of_wall q hi hs ht hW).mp h hS)
  exact ⟨⟨g, hg⟩, U.inertiaSign_of_ne_one q hi hW (fun he => hn (congrArg Subtype.val he))⟩

end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
