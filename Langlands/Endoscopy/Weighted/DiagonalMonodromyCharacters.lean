import Langlands.Endoscopy.Weighted.DiagonalLocalMonodromy
import Langlands.Endoscopy.Weighted.ToralMonodromyCharacters

/-! # Local and global characters on the diagonal cocharacter quotients -/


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
      (inferInstance : CommRing _).toCommSemiring.toSemiring)

local notation "δ" => U.lift.descent.datumAction
local notation "H" => chartDecomposition q Gal(U.T/F)

open CentralProjection ToralMonodromy Multiplicative

/-- Local monodromy is computed in the same frame as the global monodromy. -/
theorem localMonodromy_le : (U.localDatum q).range ≤ (δ).range := by
  rintro a ⟨g, rfl⟩
  exact ⟨g.val, rfl⟩

/-- Local classes map onto the global cocharacter quotient. -/
def localToGlobal : Classes (U.localDatum q) →ₗ[ℤ] Classes (δ) :=
  push (U.localMonodromy_le q)

theorem localToGlobal_project (y : D.Y) :
    U.localToGlobal q (project (U.localDatum q) y) = project (δ) y := rfl

theorem localToGlobal_surjective : Function.Surjective (U.localToGlobal q) :=
  push_surjective (U.localMonodromy_le q)

/-- Restriction of global characters in dual torus coordinates. -/
theorem restrict_character (χ : Multiplicative (Classes (δ)) →* ℂˣ) :
    characterEquiv (U.localDatum q) (χ.comp (U.localToGlobal q).toAddMonoidHom.toMultiplicative) =
      Subgroup.inclusion (fixed_antitone (U.localMonodromy_le q)) (characterEquiv (δ) χ) :=
  characterEquiv_push (U.localMonodromy_le q) χ

/-- On the centre for `S`, correcting the action and pulling back along the deck quotient
preserve precisely the original fixed subgroup. -/
theorem global_center : (originalSystem D (δ)).center S = (originalSystem D ρ).center S := by
  rw [U.lift.descent.datumAction_center]
  apply Subgroup.ext
  intro κ
  refine ⟨fun hk => ⟨?_, hk.2⟩, fun hk => ⟨fun g => hk.1 (B.projection F E U.T g), hk.2⟩⟩
  intro g
  obtain ⟨t, rfl⟩ := B.projection_surjective F E U.T g
  exact hk.1 t

theorem center_le_global : (originalSystem D ρ).center S ≤ (originalSystem D (δ)).fixed := by
  rw [← U.global_center]
  exact fun _ hk => hk.1

/-- Global characters attached to the fixed endoscopic centre. -/
def centerCharacter : (originalSystem D ρ).center S →* (Multiplicative (Classes (δ)) →* ℂˣ) :=
  (characterEquiv (δ)).symm.toMonoidHom.comp (Subgroup.inclusion U.center_le_global)

theorem centerCharacter_apply (κ : (originalSystem D ρ).center S) (y : D.Y) :
    U.centerCharacter κ (ofAdd (project (δ) y)) = κ.val (ofAdd y) := rfl

theorem centerCharacter_injective : Function.Injective U.centerCharacter :=
  (characterEquiv (δ)).symm.injective.comp (Subgroup.inclusion_injective _)

/-- Evaluation on a local cocharacter class for any representative in the induction sum. -/
theorem repCharacter_local (a : R.parameters.Lift) (y : D.Y) :
    U.centerCharacter ⟨R.rep a, R.rep_mem a⟩
      (ofAdd (U.localToGlobal q (project (U.localDatum q) y))) = R.rep a (ofAdd y) := rfl

private theorem fixed_of_cyclic (κ : DualTorus D) {f : H}
    (hc : U.localMonodromy q = Subgroup.zpowers (U.localDatum q f)) :
    κ ∈ (originalSystem D (U.localDatum q)).fixed ↔ dualAction D (U.localDatum q f) κ = κ := by
  rw [mem_fixed_iff_range]
  change U.localMonodromy q ≤ dualStabilizer κ ↔ _
  rw [hc, Subgroup.zpowers_le]
  rfl

variable [q.IsMaximal] {i : D.I} (hi : U.SimpleWall q i)

theorem fixed_regular (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    (hr : ToralRegular (U.reductionAt q)) (κ : DualTorus D) :
    κ ∈ (originalSystem D (U.localDatum q)).fixed ↔
      dualAction D (U.localDatum q (U.chartFrob q)) κ = κ :=
  U.fixed_of_cyclic q κ (U.localMonodromy_regular q hW hr)

variable {r : TameResultant B.k D.datum R.endoscopicDatum}
    (hs : Transverse.{u,v,u} B r x) (ht : B.twist.P.parameter true ∉ chartContraction q)
    (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))

include hi hs ht hW in
theorem fixed_outside (hS : i ∉ S) (κ : DualTorus D) :
    κ ∈ (originalSystem D (U.localDatum q)).fixed ↔
      dualAction D (U.localDatum q (U.chartFrob q)) κ = κ :=
  U.fixed_of_cyclic q κ (U.localMonodromy_outside q hi hs ht hW hS)

/-- The inertia condition at an endoscopic wall is fixedness under the reflection. -/
theorem fixed_wall (hS : i ∈ S) (κ : DualTorus D) :
    κ ∈ (originalSystem D (U.localDatum q)).fixed ↔
      dualAction D (RootPairing.Equiv.reflection D.datum i) κ = κ ∧
      dualAction D (U.localDatum q (U.wallFrob q hi hs ht hW)) κ = κ := by
  rw [mem_fixed_iff_range]
  change U.localMonodromy q ≤ dualStabilizer κ ↔ _
  rw [U.localMonodromy_endoscopic q hi hs ht hW hS, sup_le_iff, Subgroup.zpowers_le,
    Subgroup.zpowers_le]
  rfl

end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
