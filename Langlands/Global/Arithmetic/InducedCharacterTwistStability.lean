import Langlands.Global.Arithmetic.GeneralPositionMackeyProof
import Langlands.Representation.Twist.Definitions

/-! # The Mackey obstruction to a self-twist of an induced character -/

noncomputable section

namespace Langlands.Global.GeneralPosition

open FiniteRepresentation

universe uG uV

variable {G : Type uG} [Group G]

private def inducingVector (H : Subgroup G) (χ : H →* ℂˣ) :
    Representation.coindV H.subtype (characterLine.{uG, uV} χ).representation := by
  classical
  refine ⟨fun x => if hx : x ∈ H then ULift.up (χ ⟨x, hx⟩ : ℂ) else 0, ?_⟩
  intro h x
  change (if hx : (h : G) * x ∈ H then (ULift.up (χ ⟨(h : G) * x, hx⟩ : ℂ) :
    ULift.{uV} ℂ) else 0) =
    (χ h : ℂ) • (if hx : x ∈ H then (ULift.up (χ ⟨x, hx⟩ : ℂ) : ULift.{uV} ℂ) else 0)
  have hmem : (h : G) * x ∈ H ↔ x ∈ H := H.mul_mem_cancel_left h.property
  by_cases hx : x ∈ H
  · rw [dite_eq_left (hmem.mpr hx), dite_eq_left hx]
    have he : (⟨(h : G) * x, hmem.mpr hx⟩ : H) = h * ⟨x, hx⟩ := rfl
    rw [he, map_mul, Units.val_mul]
    rfl
  · rw [dite_eq_right (mt hmem.mp hx), dite_eq_right hx, smul_zero]

private theorem inducingVector_at_one (H : Subgroup G) (χ : H →* ℂˣ) :
    ((inducingVector.{uG, uV} H χ).val 1).down = 1 := by
  classical
  change ((if h : (1 : G) ∈ H then (ULift.up (χ ⟨1, h⟩ : ℂ) : ULift.{uV} ℂ)
    else 0)).down = 1
  rw [dite_eq_left H.one_mem]
  exact congrArg Units.val (map_one χ)

private theorem inducingVector_eigen (H : Subgroup G) (χ : H →* ℂˣ) (h : H) :
    Representation.coind H.subtype (characterLine.{uG, uV} χ).representation
        (h : G) (inducingVector H χ) = (χ h : ℂ) • inducingVector H χ := by
  classical
  apply Subtype.ext
  funext x
  change (if hx : x * (h : G) ∈ H then (ULift.up (χ ⟨x * h, hx⟩ : ℂ) :
    ULift.{uV} ℂ) else 0) =
    (χ h : ℂ) • (if hx : x ∈ H then (ULift.up (χ ⟨x, hx⟩ : ℂ) : ULift.{uV} ℂ) else 0)
  have hmem : x * (h : G) ∈ H ↔ x ∈ H := H.mul_mem_cancel_right h.property
  by_cases hx : x ∈ H
  · rw [dite_eq_left (hmem.mpr hx), dite_eq_left hx]
    have he : (⟨x * (h : G), hmem.mpr hx⟩ : H) = ⟨x, hx⟩ * h := rfl
    rw [he, map_mul, Units.val_mul]
    apply ULift.ext
    exact mul_comm _ _
  · rw [dite_eq_right (mt hmem.mp hx), dite_eq_right hx, smul_zero]

/-- If the restriction to `N` has exact stabilizer `H`, an ambient character trivial on `N`
can stabilize the induction only if its restriction to `H` is trivial. -/
def InducedCharacterTwistStabilityStatement : Prop :=
  ∀ {G : Type uG} [Group G] (N H : Subgroup G)
    [N.Normal] [H.FiniteIndex] (hNH : N ≤ H) (χ : H →* ℂˣ) (η : G →* ℂˣ)
    (_ : ∀ g : G,
      (χ.comp (Subgroup.inclusion hNH)).comp (MulAut.conjNormal g⁻¹).toMonoidHom =
        χ.comp (Subgroup.inclusion hNH) ↔ g ∈ H)
    (_ : ∀ n : N, η n = 1),
    FiniteRepresentation.Equiv (induce H (characterLine.{uG, uV} χ))
      (FiniteRepresentation.twist η (induce H (characterLine.{uG, uV} χ))) →
    ∀ h : H, η h = 1

set_option maxHeartbeats 600000 in
/-- The proof isolates the identity double coset in the equivariant-function model of
finite-index induction. -/
theorem twist_trivial_on_inducingSubgroup_of_equiv :
    InducedCharacterTwistStabilityStatement.{uG, uV} := by
  intro G _ N H _ _ hNH χ η hexact hη e
  let σ := (characterLine.{uG, uV} χ).representation
  let ρ := Representation.coind H.subtype σ
  change ρ.Equiv (Langlands.twist η ρ) at e
  let v : Representation.coindV H.subtype σ := inducingVector H χ
  let f := e.toLinearEquiv v
  have heigen (h : H) (x : G) :
      (η h : ℂ) * (f.val (x * h)).down = (χ h : ℂ) * (f.val x).down := by
    have he := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (h : G) v
    change e.toLinearEquiv (ρ h v) = (η h : ℂ) • ρ h f at he
    rw [show ρ h v = (χ h : ℂ) • v from inducingVector_eigen H χ h, map_smul] at he
    exact (congrArg (fun w : Representation.coindV H.subtype σ => (w.val x).down) he).symm
  have htranslate (x : G) (n : N) :
      (f.val (x * n)).down = (χ (Subgroup.inclusion hNH n) : ℂ) * (f.val x).down := by
    have he := heigen (Subgroup.inclusion hNH n) x
    change (η (n : G) : ℂ) * (f.val (x * n)).down = _ at he
    simpa only [hη n, Units.val_one, one_mul] using he
  have hsupport (x : G) (hx : (f.val x).down ≠ 0) : x ∈ H := by
    apply H.inv_mem_iff.mp
    apply (hexact x⁻¹).mp
    apply MonoidHom.ext
    intro n
    let nx : H := Subgroup.inclusion hNH (MulAut.conjNormal x n)
    have hn := congrArg ULift.down (f.property nx x)
    change (f.val ((nx : G) * x)).down = (χ nx : ℂ) * (f.val x).down at hn
    have hmul : (nx : G) * x = x * n := by
      change (x * (n : G) * x⁻¹) * x = x * n
      rw [mul_assoc (x * (n : G)), inv_mul_cancel, mul_one]
    rw [hmul, htranslate] at hn
    have hχ := Units.val_injective (mul_right_cancel₀ hx hn.symm)
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, inv_inv, nx] using hχ
  have hf : (f.val 1).down ≠ 0 := by
    intro hzero
    have hall (x : G) : (f.val x).down = 0 := by
      by_contra hx
      have hxH := hsupport x hx
      have h := congrArg ULift.down (f.property ⟨x, hxH⟩ 1)
      change (f.val (x * 1)).down = (χ ⟨x, hxH⟩ : ℂ) * (f.val 1).down at h
      rw [mul_one, hzero, mul_zero] at h
      exact hx h
    have hval : f = 0 := Subtype.ext (funext fun x => ULift.ext (hall x))
    have hv : v = 0 := e.toLinearEquiv.injective (hval.trans e.toLinearEquiv.map_zero.symm)
    have hv1 := congrArg (fun w : Representation.coindV H.subtype σ => (w.val 1).down) hv
    have h : (1 : ℂ) = 0 := (inducingVector_at_one.{uG, uV} H χ).symm.trans hv1
    exact one_ne_zero h
  intro h
  have hh := heigen h 1
  have hval := congrArg ULift.down (f.property h 1)
  change (f.val ((h : G) * 1)).down = (χ h : ℂ) * (f.val 1).down at hval
  rw [mul_one] at hval
  rw [one_mul, hval] at hh
  have hnonzero : (χ h : ℂ) * (f.val 1).down ≠ 0 := mul_ne_zero (Units.ne_zero _) hf
  apply Units.val_injective
  rw [Units.val_one]
  exact mul_right_cancel₀ hnonzero (hh.trans (one_mul _).symm)

end Langlands.Global.GeneralPosition
