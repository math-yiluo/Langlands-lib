import Langlands.Endoscopy.Weighted.DiagonalFrobeniusGeneration
import Langlands.Endoscopy.Weighted.DiagonalWallFrobenius
import Langlands.Endoscopy.Weighted.ToralDatumAction

/-! # Local monodromy of the diagonal root datum -/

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

local notation "δ" => U.lift.descent.datumAction
local notation "H" => chartDecomposition q Gal(U.T/F)

local notation "I₀" => q.inertia Gal(U.T/F)

local notation "c₀" => baseCard (B.twist.P.deckFixed true) q

/-- The root datum action restricted to the full decomposition group. -/
def localDatum : H →* D.datum.Aut := (δ).comp (H).subtype

/-- The local monodromy subgroup in automorphisms of the ambient root datum. -/
def localMonodromy : Subgroup D.datum.Aut := (U.localDatum q).range

/-- Image of inertia in the automorphisms of the ambient root datum. -/
def inertiaImage : Subgroup D.datum.Aut := (I₀).map (δ)

omit [q.IsMaximal] in
theorem localMonodromy_eq_map : U.localMonodromy q = (H).map (δ) := by
  apply Subgroup.ext
  intro a
  exact ⟨fun ⟨g, hg⟩ => ⟨g.val, g.property, hg⟩, fun ⟨g, hg, he⟩ => ⟨⟨g, hg⟩, he⟩⟩

theorem localMonodromy_eq {t : Gal(U.T/F)} (hf : IsChartFrob q c₀ t) :
    U.localMonodromy q = U.inertiaImage q ⊔ Subgroup.zpowers (δ t) := by
  apply eq_of_forall_ge_iff
  intro J
  rw [U.localMonodromy_eq_map q, Subgroup.map_le_iff_le_comap, (U.frob_generates q hf).le_iff,
    sup_le_iff, inertiaImage, Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
  rfl

theorem localMonodromy_unramified (hu : I₀ = ⊥) :
    U.localMonodromy q = Subgroup.zpowers (U.localDatum q (U.chartFrob q)) := by
  rw [U.localMonodromy_eq q (U.chartFrob_spec q), inertiaImage, hu, Subgroup.map_bot, bot_sup_eq]
  rfl

theorem localMonodromy_regular (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hr : ToralRegular (U.reductionAt q)) :
    U.localMonodromy q = Subgroup.zpowers (U.localDatum q (U.chartFrob q)) :=
  U.localMonodromy_unramified q ((U.base_inertia_eq_bot_iff q).mpr (U.inertia_eq_bot q hW hr))

include hi in
theorem datum_inertia_reflection (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    {g : Gal(U.T/F)} (hg : g ∈ I₀) (hn : g ≠ 1) :
    δ g = RootPairing.Equiv.reflection D.datum i := by
  apply RootPairing.Equiv.weightHom_injective
  exact (U.lift.descent.datumAction_weight g).trans ((U.base_inertia_reflection q hi hW hg hn).trans
    (RootPairing.Equiv.reflection_weightEquiv _ _).symm)

include hi in
theorem datum_commute_reflection (g : H) :
    Commute (U.localDatum q g) (RootPairing.Equiv.reflection D.datum i) := by
  apply RootPairing.Equiv.weightHom_injective
  rw [map_mul, map_mul, RootPairing.Equiv.weightHom_apply, RootPairing.Equiv.weightHom_apply,
    RootPairing.Equiv.reflection_weightEquiv]
  change (δ g.val).weightEquiv * _ = _ * (δ g.val).weightEquiv
  rw [U.lift.descent.datumAction_weight]
  exact (U.decomposition_wall q hi g.property).2

variable {r : TameResultant B.k D.datum R.endoscopicDatum}
    (hs : Transverse.{u,v,u} B r x) (ht : B.twist.P.parameter true ∉ chartContraction q)
    (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))

include hi hs ht hW in
theorem localMonodromy_outside (hS : i ∉ S) :
    U.localMonodromy q = Subgroup.zpowers (U.localDatum q (U.chartFrob q)) :=
  U.localMonodromy_unramified q ((U.base_inertia_iff_of_wall q hi hs ht hW).mpr hS)

include hi hs ht hW in
theorem inertiaImage_endoscopic (hS : i ∈ S) :
    U.inertiaImage q = Subgroup.zpowers (RootPairing.Equiv.reflection D.datum i) := by
  apply le_antisymm
  · apply Subgroup.map_le_iff_le_comap.mpr
    intro g hg
    by_cases hn : g = 1
    · rw [hn]; exact one_mem _
    rw [Subgroup.mem_comap, U.datum_inertia_reflection q hi hW hg hn]
    exact Subgroup.mem_zpowers _
  · obtain ⟨g, hg, hn⟩ := (Subgroup.bot_or_exists_ne_one (I₀)).resolve_left
      (fun h => (U.base_inertia_iff_of_wall q hi hs ht hW).mp h hS)
    exact Subgroup.zpowers_le.mpr ⟨g, hg, U.datum_inertia_reflection q hi hW hg hn⟩

theorem localMonodromy_endoscopic (hS : i ∈ S) :
    U.localMonodromy q = Subgroup.zpowers (RootPairing.Equiv.reflection D.datum i) ⊔
      Subgroup.zpowers (U.localDatum q (U.wallFrob q hi hs ht hW)) := by
  rw [U.localMonodromy_eq q (U.wallFrob_spec q hi hs ht hW), U.inertiaImage_endoscopic q hi hs ht hW hS]
  rfl

end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
