import Langlands.Endoscopy.Weighted.ToralGaloisRestriction
import Langlands.Endoscopy.Weighted.CentralProjection.FixedDual

/-! # Root datum monodromy and the fixed centre -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ToralGaloisAction
open Nonstandard CentralProjection Multiplicative

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {D : BasedDatum} {F L : Type*} [Field F] [Field L] [Algebra F L]
    {ρ : Gal(L/F) →* D.datum.Aut} {S : Set D.I} {X : ToralPoint D L}
    (A : ToralGaloisAction ρ S X)

private theorem lift_levi {w : D.X ≃ₗ[ℤ] D.X} (hw : w ∈ leviWeyl D S) :
    ∃ a ∈ Subgroup.closure (RootPairing.Equiv.reflection D.datum '' S),
      RootPairing.Equiv.weightHom D.datum a = w := by
  change w ∈ (Subgroup.closure (RootPairing.Equiv.reflection D.datum '' S)).map
    (RootPairing.Equiv.weightHom D.datum)
  rw [MonoidHom.map_closure, Set.image_image]
  simpa only [leviWeyl, RootPairing.Equiv.weightHom_apply,
    RootPairing.Equiv.reflection_weightEquiv] using hw

private theorem lift_exists (g : Gal(L/F)) :
    ∃ a : D.datum.Aut, RootPairing.Equiv.weightHom D.datum a = A.action g := by
  obtain ⟨w, hw, he⟩ := A.coset g
  obtain ⟨a, _, rfl⟩ := lift_levi hw
  exact ⟨a * ρ g, (map_mul _ _ _).trans he.symm⟩

/-- The unique action on the root datum inducing the corrected action on characters. -/
def datumAction : Gal(L/F) →* D.datum.Aut where
  toFun g := (A.lift_exists g).choose
  map_one' := by
    apply RootPairing.Equiv.weightHom_injective
    rw [(A.lift_exists 1).choose_spec, map_one, map_one]
  map_mul' g t := by
    apply RootPairing.Equiv.weightHom_injective
    rw [(A.lift_exists (g * t)).choose_spec, map_mul, map_mul, (A.lift_exists g).choose_spec,
      (A.lift_exists t).choose_spec]

theorem datumAction_weight (g : Gal(L/F)) : (A.datumAction g).weightEquiv = A.action g :=
  (A.lift_exists g).choose_spec

theorem datumAction_coset (g : Gal(L/F)) : A.datumAction g * (ρ g)⁻¹ ∈
    Subgroup.closure (RootPairing.Equiv.reflection D.datum '' S) := by
  obtain ⟨w, hw, he⟩ := A.coset g
  obtain ⟨a, ha, hw'⟩ := lift_levi hw
  have e : A.datumAction g * (ρ g)⁻¹ = a := by
    apply RootPairing.Equiv.weightHom_injective
    rw [map_mul, map_inv, hw']
    change (A.datumAction g).weightEquiv * (ρ g).weightEquiv⁻¹ = w
    rw [A.datumAction_weight, he, mul_inv_cancel_right]
  exact e.symm ▸ ha

theorem datumAction_enlarge {M : Set D.I} {σ : Gal(L/F) →* D.datum.Aut} (h : S ⊆ M)
    (ht : ∀ τ, (ρ τ).weightEquiv * (σ τ).weightEquiv⁻¹ ∈ leviWeyl D M) :
    (A.enlarge h ht).datumAction = A.datumAction := by
  apply MonoidHom.ext
  intro g
  apply RootPairing.Equiv.weightHom_injective
  exact ((A.enlarge h ht).datumAction_weight g).trans (A.datumAction_weight g).symm

theorem datumAction_restrict {Q K : Type*} [Field Q] [Field K] [Algebra Q K]
    (i : L →+* K) (p : Gal(K/Q) →* Gal(L/F)) (η : Gal(K/Q) →* D.datum.Aut)
    (hp : ∀ τ x, i (p τ x) = τ (i x)) (hη : ∀ τ, ρ (p τ) = η τ) :
    (A.restrict i p η hp hη).datumAction = A.datumAction.comp p := by
  apply MonoidHom.ext
  intro g
  apply RootPairing.Equiv.weightHom_injective
  exact ((A.restrict i p η hp hη).datumAction_weight g).trans (A.datumAction_weight (p g)).symm

theorem fixes_of_coroot {κ : DualTorus D} (hκ : ∀ i ∈ S, κ (ofAdd (D.datum.coroot i)) = 1)
    {a : D.datum.Aut} (ha : a ∈ Subgroup.closure (RootPairing.Equiv.reflection D.datum '' S)) :
    dualAction D a κ = κ := by
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := ha
    apply MonoidHom.ext
    intro y
    change κ (ofAdd (D.datum.coreflection i y.toAdd)) = κ (ofAdd y.toAdd)
    rw [RootPairing.coreflection_apply, ofAdd_sub, ofAdd_zsmul, map_div, map_zpow, hκ i hi,
      one_zpow, div_one]
  | one => rfl
  | mul _ _ _ _ ha hb => rw [map_mul, MulAut.mul_apply, hb, ha]
  | inv _ _ ha => rw [map_inv]; exact (MulEquiv.symm_apply_eq _).mpr ha.symm

theorem dual_fixed_iff {κ : DualTorus D} (hκ : ∀ i ∈ S, κ (ofAdd (D.datum.coroot i)) = 1)
    (g : Gal(L/F)) : dualAction D (A.datumAction g) κ = κ ↔ dualAction D (ρ g) κ = κ := by
  let w := A.datumAction g * (ρ g)⁻¹
  have hw : dualAction D w κ = κ := fixes_of_coroot hκ (A.datumAction_coset g)
  have e : A.datumAction g = w * ρ g := (inv_mul_cancel_right _ _).symm
  rw [e, map_mul, MulAut.mul_apply]
  exact ⟨fun h => (dualAction D w).injective (h.trans hw.symm), fun h => by rw [h, hw]⟩

theorem datumAction_center : (originalSystem D A.datumAction).center S =
    (originalSystem D ρ).center S := by
  apply Subgroup.ext
  intro κ
  exact ⟨fun h => ⟨fun g => (A.dual_fixed_iff h.2 g).mp (h.1 g), h.2⟩,
    fun h => ⟨fun g => (A.dual_fixed_iff h.2 g).mpr (h.1 g), h.2⟩⟩

end Langlands.Endoscopy.Weighted.ToralGaloisAction
