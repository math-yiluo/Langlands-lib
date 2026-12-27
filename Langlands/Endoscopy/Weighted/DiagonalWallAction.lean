import Langlands.Endoscopy.Weighted.DiagonalNormalizationAction
import Langlands.Endoscopy.Weighted.DiagonalAmbientWall
import Langlands.Endoscopy.Weighted.LeviCutSpaces
import Langlands.Endoscopy.Weighted.ToralGaloisRestriction

/-! # The decomposition group on a transverse root pair -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

variable {D : BasedDatum}

theorem ToralGaloisAction.action_root_reflection {F L : Type*} [Field F] [Field L]
    [Algebra F L] {ρ : Gal(L/F) →* D.datum.Aut} {S : Set D.I} {Y : ToralPoint D L}
    (W : ToralGaloisAction ρ S Y) (g : Gal(L/F)) (i : D.I) :
    ∃ j, W.action g (D.datum.root i) = D.datum.root j ∧
      W.action g * D.datum.reflection i = D.datum.reflection j * W.action g := by
  obtain ⟨w, hw, h⟩ := W.coset g
  have hm := leviWeyl_le S hw
  rw [leviWeyl_univ] at hm
  obtain ⟨e, he⟩ := hm
  have he' : e.val.weightEquiv = w := he
  let θ := e.val * ρ g
  have ht : θ.weightEquiv = W.action g := by
    rw [h, ← he']
    exact (RootPairing.Equiv.weightHom D.datum).map_mul _ _
  rw [← ht]
  refine ⟨θ.indexEquiv i, RootPairing.Hom.root_weightMap_apply D.datum D.datum i θ.toHom, ?_⟩
  ext x
  exact θ.weightEquiv_reflection _ _

private theorem root_ne_negative (i : D.I) : D.datum.root i ≠ -D.datum.root i := by
  intro he
  have hp := congrArg (D.datum.coroot' i) he
  rw [map_neg, D.datum.root_coroot'_eq_pairing, D.datum.pairing_same] at hp
  norm_num at hp

section Sign
variable {G X : Type*} [Group G] [AddCommGroup X] (w : G →* (X ≃ₗ[ℤ] X))
    (x : X) (hn : x ≠ -x) (h : ∀ g, w g x = x ∨ w g x = -x)

/-- The character of a group acting on an opposite pair in a lattice. -/
def oppositePairSign : G →* ℤˣ := by
  classical
  refine ⟨⟨fun g => if w g x = x then 1 else -1, ?_⟩, ?_⟩
  · simp
  · intro g t
    simp only [map_mul, LinearEquiv.mul_apply]
    rcases h t with ht | ht
    · simp [ht]
    · rcases h g with hg | hg <;> simp [ht, hg, hn.symm]

include hn h in
theorem oppositePairSign_eq_one (g : G) : oppositePairSign w x hn h g = 1 ↔ w g x = x := by
  classical
  change (if w g x = x then (1 : ℤˣ) else -1) = 1 ↔ _
  split
  · simp_all
  · have hne : (-1 : ℤˣ) ≠ 1 := fun he => by
      have := congrArg (fun a : ℤˣ => (a : ℤ)) he
      norm_num at this
    simp_all

end Sign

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

include hi in
theorem decomposition_wall {g : Gal(U.T/F)} (hg : g ∈ H) :
    (W g (D.datum.root i) = D.datum.root i ∨ W g (D.datum.root i) = -D.datum.root i) ∧
      Commute (W g) (D.datum.reflection i) := by
  obtain ⟨j, hj, he⟩ := U.lift.descent.action_root_reflection g i
  have hz : U.lift.integralVector (D.datum.root j) ∈ q := by
    rw [← hj, U.baseAction_vector, chartDecomposition_mem_iff q hg]
    exact hi.2.1
  have hs := hi.1.2 j (Ideal.algebraMap_residueField_eq_zero.mpr hz)
  refine ⟨by rw [hj]; exact hs, ?_⟩
  have hr : D.datum.reflection j = D.datum.reflection i := by
    rcases hs with hs | hs
    · rw [D.datum.root.injective hs]
    · have hm : j = D.datum.reflectionPerm i i := by
        apply D.datum.root.injective
        rw [D.datum.root_reflectionPerm, D.datum.reflection_apply_self, hs]
      rw [hm, D.datum.reflection_reflectionPerm, ← sq, D.datum.reflection_sq, one_mul]
  rw [hr] at he
  exact he

/-- The sign character of the full decomposition group on the vanishing pair. -/
def wallSign : H →* ℤˣ :=
  oppositePairSign ((W).comp (H).subtype) (D.datum.root i) (root_ne_negative i)
    (fun g => (U.decomposition_wall q hi g.property).1)

theorem wallSign_eq_one (g : H) : U.wallSign q hi g = 1 ↔ W g.val (D.datum.root i) = D.datum.root i :=
  oppositePairSign_eq_one _ _ _ _ g

include hi in
theorem decomposition_fixed_outside (hc : InvariantCut σ M) (hout : i ∉ M)
    {g : Gal(U.T/F)} (hg : g ∈ H) : W g (D.datum.root i) = D.datum.root i := by
  obtain ⟨z, hz, hm⟩ := hc
  let δ := σ.comp (B.projection F E U.T)
  let V := U.lift.descent.enlarge (σ := δ) R.subset (fun t => R.weight_twist _)
  obtain ⟨w, hw, he⟩ := V.coset g
  have hf : z (W g (D.datum.root i)) = z (D.datum.root i) := by
    change z (V.action g _) = _
    rw [he, LinearEquiv.mul_apply, leviWeyl_fixes hw z (fun j hj => (hm j).mp hj)]
    exact hz _ _
  refine (U.decomposition_wall q hi hg).1.resolve_right fun h => hout ((hm i).mpr ?_)
  rw [h, map_neg] at hf
  omega

theorem wallSign_trivial_outside (hc : InvariantCut σ M) (hout : i ∉ M) :
    U.wallSign q hi = 1 := by
  apply MonoidHom.ext
  intro g
  exact (U.wallSign_eq_one q hi g).mpr (U.decomposition_fixed_outside q hi hc hout g.property)

end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
