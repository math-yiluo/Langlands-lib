import Langlands.Endoscopy.Cover.EndoscopicSL2WeilProof
import Langlands.Endoscopy.TransferFactor.SL2

/-! # The pairing for the quadratic relative Weil group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 TransferFactor Multiplicative
open scoped Classical QuadraticAlgebra
attribute [local instance] quadraticSmul quadraticAction

variable {F : Type} [Field F] (d : F) (u : Fˣ)
local notation "W" => Relative d u
local notation "q" => parity d u
local notation "i₀" => unitLift d u
local notation "j₀" => flipLift d u

/-- The character on the norm-one torus determined by the relative Weil kernel.
Use the trivial character for functions whose restrictions do not descend. -/
def relativePair (c : W → SL2.Dual) : Torus d →* ℂˣ :=
  if h : ∃ θ : Torus d →* ℂˣ, ∀ x, θ (hilbertMap d x) = c (i₀ x) (ofAdd 1) then h.choose else 1

private theorem relativePair_spec {c : W → SL2.Dual}
    (h : ∃ θ : Torus d →* ℂˣ, ∀ x, θ (hilbertMap d x) = c (i₀ x) (ofAdd 1)) (x : (Extension d)ˣ) :
    relativePair d u c (hilbertMap d x) = c (i₀ x) (ofAdd 1) := by
  rw [relativePair, dite_eq_left h]
  exact h.choose_spec x

theorem dualAct_unitLift (t : SL2.Dual) (x : (Extension d)ˣ) :
    dualAct q latticeSign (i₀ x) t = t := by
  apply MonoidHom.ext
  intro a
  change t (ofAdd (((1 : ℤˣ)⁻¹ : ℤˣ).val * a.toAdd)) = _
  simp

theorem dualAct_flipLift (t : SL2.Dual) : dualAct q latticeSign j₀ t = t⁻¹ := by
  apply MonoidHom.ext
  intro a
  change t (ofAdd (((-1 : ℤˣ)⁻¹ : ℤˣ).val * a.toAdd)) = (t a)⁻¹
  simp

private theorem flip_unit (x : (Extension d)ˣ) : j₀ * i₀ x = i₀ (star x) * j₀ := by
  apply NormalizedTwoCocycle.Extension.ext
  · change 1 * (if (-1 : ℤˣ) = 1 then x else star x) *
      (if (-1 : ℤˣ) = 1 ∨ (1 : ℤˣ) = 1 then 1 else scalarUnits d u) =
      star x * (if (1 : ℤˣ) = 1 then 1 else star 1) *
      (if (1 : ℤˣ) = 1 ∨ (-1 : ℤˣ) = 1 then 1 else scalarUnits d u)
    simp
  · simp [flipLift, unitLift]

variable {d u} {c : Relative d u → SL2.Dual}

/-- Evaluation at the generating cocharacter after restriction to the Weil kernel. -/
def kernelCharacter (hc : IsDualCocycle (parity d u) latticeSign c) : (Extension d)ˣ →* ℂˣ :=
  MonoidHom.mk' (fun x => c (i₀ x) (ofAdd 1)) (by
    intro x y
    rw [map_mul, hc, dualAct_unitLift, MonoidHom.mul_apply])

theorem kernelCharacter_star (hc : IsDualCocycle q latticeSign c) (x : (Extension d)ˣ) :
    kernelCharacter hc (star x) = (kernelCharacter hc x)⁻¹ := by
  have he := DFunLike.congr_fun (congrArg c (flip_unit d u x)) (ofAdd 1)
  rw [hc, hc, dualAct_flipLift, dualAct_unitLift, MonoidHom.mul_apply, MonoidHom.mul_apply,
    MonoidHom.inv_apply, mul_comm] at he
  exact (mul_right_cancel he).symm

private theorem kernelCharacter_norm (hc : IsDualCocycle q latticeSign c) (a : Fˣ)
    (ha : a ∈ normSubgroup d) : kernelCharacter hc (scalarUnits d a) = 1 := by
  obtain ⟨x, rfl⟩ := ha
  have he : scalarUnits d (Units.map (Algebra.norm F (S := Extension d)) x) = x * star x := by
    apply Units.ext
    change algebraMap F (Extension d) (Algebra.norm F x.val) = x.val * star x.val
    rw [norm_eq, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  rw [he, map_mul, kernelCharacter_star, mul_inv_cancel]

private theorem kernelCharacter_flip_sq (hc : IsDualCocycle q latticeSign c) :
    kernelCharacter hc (scalarUnits d u) = 1 := by
  have he : j₀ * j₀ = i₀ (scalarUnits d u) := by
    apply NormalizedTwoCocycle.Extension.ext
    · change 1 * (if (-1 : ℤˣ) = 1 then 1 else star 1) *
        (if (-1 : ℤˣ) = 1 ∨ (-1 : ℤˣ) = 1 then 1 else scalarUnits d u) = scalarUnits d u
      simp
    · simp [flipLift, unitLift]
  change c (i₀ (scalarUnits d u)) (ofAdd 1) = 1
  rw [← he, hc, dualAct_flipLift, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_cancel]

variable [Fact (¬ IsSquare d)] (hl : LocalClasses d) (hu : u ∉ normSubgroup d)

include hl hu in
theorem kernelCharacter_scalar (hc : IsDualCocycle q latticeSign c) (a : Fˣ) :
    kernelCharacter hc (scalarUnits d a) = 1 := by
  by_cases ha : a ∈ normSubgroup d
  · exact kernelCharacter_norm hc a ha
  obtain ⟨e, -⟩ := hl.1
  have hn (b : Fˣ) (hb : b ∉ normSubgroup d) : e (QuotientGroup.mk b) = -1 := by
    refine (Int.units_eq_one_or _).resolve_left fun h => hb ?_
    exact (QuotientGroup.eq_one_iff _).mp (e.injective (h.trans (map_one e).symm))
  have hdiv : a / u ∈ normSubgroup d :=
    QuotientGroup.eq_iff_div_mem.mp (e.injective ((hn a ha).trans (hn u hu).symm))
  have h := kernelCharacter_norm hc _ hdiv
  rwa [map_div, map_div, kernelCharacter_flip_sq, div_one] at h

variable [CharZero F]

include hl hu in
/-- Base change to the splitting field for every relative dual cocycle. -/
theorem relativePair_apply (hc : IsDualCocycle q latticeSign c) (x : (Extension d)ˣ) :
    relativePair d u c (hilbertMap d x) = c (i₀ x) (ofAdd 1) := by
  apply relativePair_spec
  have hk : (hilbertMap d).ker ≤ (kernelCharacter hc).ker := by
    intro y hy
    obtain ⟨a, rfl⟩ := (hilbertMap_eq_one_iff y).mp hy
    exact kernelCharacter_scalar hl hu hc a
  refine ⟨(hilbertMap d).liftOfSurjective hilbertMap_surjective ⟨kernelCharacter hc, hk⟩, ?_⟩
  intro y
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

include hl hu in
theorem relativePair_isTorusPairing : IsTorusPairing (parity d u) latticeSign (relativePair d u) := by
  constructor
  · intro c c' hc hc'
    have he : ∀ x, (relativePair d u c * relativePair d u c') (hilbertMap d x) =
        (c * c') (i₀ x) (ofAdd 1) := by
      intro x
      rw [MonoidHom.mul_apply, relativePair_apply hl hu hc, relativePair_apply hl hu hc']
      rfl
    apply MonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := hilbertMap_surjective z
    exact (relativePair_spec d u ⟨_, he⟩ x).trans (he x).symm
  · intro t
    have he : ∀ x, (1 : Torus d →* ℂˣ) (hilbertMap d x) =
        (dualAct q latticeSign (i₀ x) t * t⁻¹) (ofAdd 1) := by
      intro x
      rw [dualAct_unitLift, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_cancel,
        MonoidHom.one_apply]
    apply MonoidHom.ext
    intro z
    obtain ⟨x, rfl⟩ := hilbertMap_surjective z
    exact (relativePair_spec d u (c := fun w => dualAct q latticeSign w t * t⁻¹) ⟨_, he⟩ x).trans
      (he x).symm

section Choice
variable [TopologicalSpace (Relative d u)]
  (C : SL2.Choice d (Relative d u))
  (ha : ∀ w, C.ρ (C.q w) = latticeSign (parity d u w))

omit [CharZero F] in
include ha in
private theorem choice_act (w : Relative d u) (t : SL2.Dual) :
    dualAct C.q C.ρ w t = dualAct q latticeSign w t := by
  rw [dualAct, dualAct, ← map_inv, ← map_inv, ha]

include hl hu ha in
theorem relativePair_choice : IsTorusPairing C.q C.ρ (relativePair d u) := by
  have hp := relativePair_isTorusPairing hl hu
  constructor
  · intro c c' hc hc'
    simp only [IsDualCocycle, choice_act C ha] at hc hc'
    exact hp.map_mul c c' hc hc'
  · intro t
    simp only [choice_act C ha]
    exact hp.coboundary t

variable [IsTopologicalGroup (Relative d u)]

include hl hu ha in
/-- The base change hypothesis of the classical calculation for the relative model. -/
theorem relativePair_baseChange (hi : C.lift = unitLift d u) (hp : C.pair = relativePair d u) :
    SL2.BaseChange C := by
  intro c _ hc x
  simp only [IsDualCocycle, choice_act C ha] at hc
  rw [hp, hi]
  exact relativePair_apply hl hu hc x

end Choice
end Langlands.Endoscopy.Cover.EndoscopicSL2
