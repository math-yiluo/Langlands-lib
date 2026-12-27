import Langlands.Endoscopy.Weighted.DiagramToralRestriction
import Langlands.Ngo.Endoscopy.KappaBase

/-! # The based action of the neutral subsystem from the first root rays -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Multiplicative Langlands.Ngo
open Langlands.LinearAlgebra.RootDatumEllipticDescent

namespace DiagramFixedLattice.Tests
variable {D M G : BasedDatum.{0,0,0}} {X : DiagramFixedLattice D M G}
  {K : Type} [Field K] {ε : M.X →+ Additive Kˣ} {s : D.Y →+ Additive ℂˣ}
  (U : X.Tests ε s) (R : X.Reflections)

include U R in
/-- Preservation of the neutral subsystem follows from the fixed-to-quotient
square, even without invariance of the dual point on the full lattice. -/
theorem stable (a : M.datum.Aut) (b : G.datum.Aut)
    (hs : ∀ y, X.π (X.g (b.coweightEquiv.symm y)) = a.coweightEquiv.symm (X.π (X.g y)))
    (j : G.I) : (s (X.g (G.datum.coroot j))).toMul = 1 ↔
      (s (X.g (G.datum.coroot (b.indexEquiv j)))).toMul = 1 := by
  rw [U.neutral R, U.neutral R]
  have hr (i : M.I) : X.toral.OnRay (M.datum.root i) j ↔
      X.toral.OnRay (M.datum.root (a.indexEquiv i)) (b.indexEquiv j) := by
    unfold DiagramAmbient.OnRay
    refine exists_congr fun n => and_congr_right fun _ => ?_
    change (∀ y, M.datum.root' i (X.π (X.g y)) = n * G.datum.root' j y) ↔
      ∀ y, M.datum.root' (a.indexEquiv i) (X.π (X.g y)) = n * G.datum.root' (b.indexEquiv j) y
    constructor
    · intro h y
      obtain ⟨z, rfl⟩ := b.coweightEquiv.symm.surjective y
      rw [hs, a.root'_coweightEquiv, b.root'_coweightEquiv]
      exact h z
    · intro h y
      have e := h (b.coweightEquiv.symm y)
      rw [hs, a.root'_coweightEquiv, b.root'_coweightEquiv] at e
      exact e
  exact ⟨fun ⟨i, hi⟩ => ⟨_, (hr i).mp hi⟩, fun ⟨k, hk⟩ => by
    obtain ⟨i, rfl⟩ := a.indexEquiv.surjective k
    exact ⟨i, (hr i).mpr hk⟩⟩

end DiagramFixedLattice.Tests

/-- An action preserving the set of coroots killed by the dual point. -/
structure DiagramNeutralAction (A : BasedDatum.{0,0,0}) (κ : Multiplicative A.Y →* ℂˣ)
    (Γ : Type) [Group Γ] where
  act : Γ →* A.datum.Aut
  stable : ∀ σ i, κ (ofAdd (A.datum.coroot i)) = 1 ↔
    κ (ofAdd (A.datum.coroot ((act σ).indexEquiv i))) = 1

namespace DiagramNeutralAction
variable {A : BasedDatum.{0,0,0}} {κ : Multiplicative A.Y →* ℂˣ}
  {Γ : Type} [Group Γ] (S : DiagramNeutralAction A κ Γ)

/-- Restriction to the neutral roots keeps both lattice actions. -/
def restrict : Γ →* (kappaRootDatum A κ).Aut where
  toFun σ :=
    { weightMap := (S.act σ).weightMap
      coweightMap := (S.act σ).coweightMap
      indexEquiv := (S.act σ).indexEquiv.subtypeEquiv (S.stable σ)
      weight_coweight_transpose := (S.act σ).weight_coweight_transpose
      root_weightMap := funext fun i => RootPairing.Hom.root_weightMap_apply _ _ i.val (S.act σ).toHom
      coroot_coweightMap := funext fun i => RootPairing.Hom.coroot_coweightMap_apply _ _ i.val (S.act σ).toHom
      bijective_weightMap := (S.act σ).bijective_weightMap
      bijective_coweightMap := (S.act σ).bijective_coweightMap }
  map_one' := by
    apply RootPairing.Equiv.weightHom_injective (kappaRootDatum A κ)
    ext x
    change (S.act 1).weightMap x = x
    rw [map_one]; rfl
  map_mul' σ τ := by
    apply RootPairing.Equiv.weightHom_injective (kappaRootDatum A κ)
    ext x
    change (S.act (σ * τ)).weightMap x = (S.act σ * S.act τ).weightMap x
    rw [map_mul]

variable (A κ) in
def base : (kappaRootDatum A κ).Base := (kappaBase A κ).exists.choose

theorem base_spec : IsKappaBase A κ (base A κ) := (kappaBase A κ).exists.choose_spec

/-- The pinning action of the subsystem, with the base inherited from the ambient datum. -/
def star : Γ →* basedAutomorphisms (kappaRootDatum A κ) (base A κ) :=
  ((basedProj (base A κ)).comp S.restrict).codRestrict _ fun _ => basedProj_mem _ _

theorem ordinary (σ : Γ) : ∃ w : (kappaRootDatum A κ).weylGroup, ∀ y,
    (w.val * (S.star σ).val).coweightEquiv.symm y = (S.act σ).coweightEquiv.symm y := by
  have hw : (S.star σ).val * (S.restrict σ)⁻¹ ∈ (kappaRootDatum A κ).weylGroup :=
    basedProj_mul_inv_mem _ _
  refine ⟨⟨_, inv_mem hw⟩, fun y => ?_⟩
  change (((S.star σ).val * (S.restrict σ)⁻¹)⁻¹ * (S.star σ).val).coweightEquiv.symm y = _
  rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
  apply (S.act σ).coweightEquiv.injective
  exact ((S.restrict σ).coweightEquiv.apply_symm_apply y).trans
    ((S.act σ).coweightEquiv.apply_symm_apply y).symm

end DiagramNeutralAction
end Langlands.Endoscopy.Weighted
