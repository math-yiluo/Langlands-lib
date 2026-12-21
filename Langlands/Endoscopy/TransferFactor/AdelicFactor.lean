import Langlands.Endoscopy.TransferFactor.GlobalInvariant

/-! # The adelic factor at chosen rational torus images -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.LocalDuality

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))

/-- The diagonal map on group points. -/
abbrev diagonal : Lie.AffinePoints G F →* AdelicGroupPoints F G :=
  AdelicGroupPoints.rational F G

variable {F G} {G₀ : GroupScheme (Spec (CommRingCat.of F))}

/-- The adelic conjugacy class has a rational representative. -/
def MeetsRational (δ : AdelicGroupPoints F G) : Prop :=
  ∃ (x : AdelicGroupPoints F G) (δ₀ : Lie.AffinePoints G F), x * δ * x⁻¹ = diagonal F G δ₀

variable (p : LiftedTwist F G G₀) (a : Maximal F G₀)
    (γT : Lie.AffinePoints a.T.toGrp F) (δ : AdelicGroupPoints F G)
    (sT : Multiplicative ((p.choice a).lattice (AlgebraicClosure F)) →* ℂˣ)

open Classical in
/-- The single-torus pairing at the chosen embedding, extended by zero when the
relation has no value. -/
def dAt : ℂ :=
  if h : ∃ d, HasDValueAt p a γT δ sT d then (h.choose : ℂ) else 0

theorem dAt_eq (hu : ∃! d, HasDValueAt p a γT δ sT d) {d : ℂˣ}
    (hd : HasDValueAt p a γT δ sT d) : dAt p a γT δ sT = (d : ℂ) := by
  rw [dAt, dite_eq_left hu.exists, hu.unique hu.exists.choose_spec hd]

theorem dAt_eq_zero_iff : dAt p a γT δ sT = 0 ↔ ¬ ∃ d, HasDValueAt p a γT δ sT d := by
  unfold dAt
  split <;> simp_all

theorem dAt_of_not_image (h : ¬ IsAdelicImageAt p a γT δ) : dAt p a γT δ sT = 0 := by
  apply (dAt_eq_zero_iff p a γT δ sT).2
  rintro ⟨_, _, _, ⟨g, _, _, hg, _⟩, _⟩
  exact h ⟨g, hg⟩

/-- With the class unique and the dual restriction fixed, global duality gives
exactly one value for the single-torus pairing. -/
theorem existsUnique_hasDValueAt (hTN : GlobalTorusTateNakayamaStatement)
    (hu : ∃! y, HasMuT p a γT δ y)
    (κ : fixedDual (geometricAction F (p.choice a).scTorus))
    (hκ : κ.val = scRestriction F (AlgebraicClosure F) (p.choice a) sT) :
    ∃! d, HasDValueAt p a γT δ sT d := by
  obtain ⟨e, he, -⟩ := (hTN F (p.choice a).scTorus (p.choice a).scPreimage_isTorus).2
  obtain ⟨y, hy, hyu⟩ := hu
  refine ⟨e y (component _ κ), ⟨y, κ, hy, hκ, (he y κ _).1 rfl⟩, ?_⟩
  rintro v ⟨y', κ', hy', hκ', hv⟩
  obtain rfl := hyu y' hy'
  obtain rfl : κ' = κ := Subtype.ext (hκ'.trans hκ.symm)
  exact ((he _ _ _).2 hv).symm

variable (b : Maximal F G₀) (γT' : Lie.AffinePoints b.T.toGrp F)
    (γG' : Lie.AffinePoints G F)
    (sT' : Multiplicative ((p.choice b).lattice (AlgebraicClosure F)) →* ℂˣ)

/-- The LS §6.3 adelic factor at fixed embedding data. The reference point of `G`
is rational and contributes the numerator. -/
def deltaAt : ℂ := dAt p b γT' (diagonal F G γG') sT' / dAt p a γT δ sT

theorem deltaAt_of_not_image (h : ¬ IsAdelicImageAt p a γT δ) :
    deltaAt p a γT δ sT b γT' γG' sT' = 0 := by
  rw [deltaAt, dAt_of_not_image p a γT δ sT h, div_zero]

theorem deltaAt_of_not_reference (h : ¬ IsAdelicImageAt p b γT' (diagonal F G γG')) :
    deltaAt p a γT δ sT b γT' γG' sT' = 0 := by
  rw [deltaAt, dAt_of_not_image p b γT' _ sT' h, zero_div]

end Langlands.Endoscopy.TransferFactor.Global
