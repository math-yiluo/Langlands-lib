import Langlands.Endoscopy.Weighted.RootNorm

/-! # Signed denominators and ramified root characters -/

noncomputable section
open IsLocalRing
namespace Langlands.Endoscopy.Weighted.RootCharacter
open LocalGalois LocalGalois.Separable

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
  {L : Type*} [NormedField L] [Algebra F L] [Algebra.IsAlgebraic F L]
  (hL : ∀ z : L, ‖z‖ = spectralNorm F L z) (σ : Gal(L/F)) (hs : Function.Involutive σ)

include hL in
theorem norm_one_iff (x : extensionIntegers F L) :
    ‖(x : L)‖ = 1 ↔ residue _ x ≠ 0 := by
  rw [residue_ne_zero_iff_isUnit, Separable.isUnit_iff_eq_one, hL]
  exact (NNReal.coe_eq_one (r := spectralValuation F L x))

include hL hs in
/-- Choose a nonzero anti-invariant, a unit when the involution moves a residue. -/
theorem exists_signed (hne : σ ≠ 1) :
    ∃ a : Lˣ, σ (a : L) = -(a : L) ∧ (σ ∉ inertia F L → ‖(a : L)‖ = 1) := by
  have sign (x : L) : σ (σ x - x) = -(σ x - x) := by rw [map_sub, hs, neg_sub]
  by_cases hi : σ ∈ inertia F L
  · have h : ∃ x, σ x ≠ x := by
      by_contra! he
      exact hne (AlgEquiv.ext he)
    obtain ⟨x, hx⟩ := h
    exact ⟨Units.mk0 (σ x - x) (sub_ne_zero.mpr hx), sign x, fun hn => (hn hi).elim⟩
  rw [mem_inertia_iff] at hi
  push Not at hi
  obtain ⟨x, hx⟩ := hi
  have hu : ‖σ (x : L) - x‖ = 1 := (norm_one_iff hL (integerAut F L σ x - x)).mpr
    (by rw [map_sub]; exact sub_ne_zero.mpr hx)
  have hn : σ (x : L) - x ≠ 0 := by intro he; simp [he] at hu
  exact ⟨Units.mk0 _ hn, sign x, fun _ => hu⟩

/-- A signed denominator chosen by taking the difference of conjugates. -/
def signed (hne : σ ≠ 1) : Lˣ := (exists_signed hL σ hs hne).choose

@[simp] theorem signed_sign (hne : σ ≠ 1) :
    σ (signed hL σ hs hne : L) = -(signed hL σ hs hne : L) :=
  (exists_signed hL σ hs hne).choose_spec.1

theorem signed_unit (hne : σ ≠ 1) (hn : σ ∉ inertia F L) :
    ‖(signed hL σ hs hne : L)‖ = 1 := (exists_signed hL σ hs hne).choose_spec.2 hn

private theorem nonsquare {k : Type*} [Field k] [Finite k] (h2 : (2 : k) ≠ 0) :
    ∃ z : k, z ≠ 0 ∧ ∀ t : k, t ^ 2 ≠ z := by
  have hn : ¬ Function.Surjective (fun t : k => t ^ 2) := by
    intro h
    have h' : (-1 : k) = 1 := Finite.injective_iff_surjective.mpr h (by simp)
    exact h2 (by rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact h')
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨z, hz⟩ := hn
  exact ⟨z, by intro he; exact hz 0 (by simp [he]), hz⟩

variable [Finite (ResidueField (extensionIntegers F L))]

include hL hs in
/-- Trivial residue action in odd residue characteristic gives a fixed unit
outside the image of the norm. -/
theorem exists_fixed_nonnorm (h2 : ‖(2 : L)‖ = 1) (hi : σ ∈ inertia F L) :
    ∃ x : fixedUnits σ.toRingEquiv, ‖(x.val : L)‖ = 1 ∧
      x ∉ (relativeNorm σ.toRingEquiv hs).range := by
  let O := extensionIntegers F L
  have ht : (2 : ResidueField O) ≠ 0 := by
    rw [← map_ofNat (residue O) 2]
    exact (norm_one_iff hL _).mp (by
      change ‖O.subtype 2‖ = 1
      rw [map_ofNat, h2])
  obtain ⟨z, hz, hns⟩ := nonsquare ht
  obtain ⟨w, hw⟩ := residue_surjective (z / 2)
  let a := w + integerAut F L σ w
  have ha : residue O a = z := by
    unfold a
    rw [map_add, (mem_inertia_iff F L σ).mp hi w, hw, ← two_mul,
      mul_div_cancel₀ _ ht]
  have hu : ‖(a : L)‖ = 1 := (norm_one_iff hL a).mpr (ha ▸ hz)
  have hne : (a : L) ≠ 0 := by intro he; simp [he] at hu
  let x : fixedUnits σ.toRingEquiv := ⟨Units.mk0 _ hne, by
    change σ ((w : L) + σ w) = w + σ w
    rw [map_add, hs, add_comm]⟩
  refine ⟨x, hu, ?_⟩
  rintro ⟨y, hy⟩
  have he : (y : L) * σ y = a := congrArg (fun u => (u.val : L)) hy
  have hy' : ‖(y : L)‖ = 1 := by
    have hn : ‖σ (y : L)‖ = ‖(y : L)‖ := by rw [hL, hL (y : L), ← spectralNorm_eq_of_equiv σ]
    rw [← he, norm_mul, hn, ← pow_two, sq_eq_one_iff] at hu
    exact hu.resolve_right (by have := norm_nonneg (y : L); linarith)
  let b : O := ⟨y, show spectralNorm F L (y : L) ≤ 1 by rw [← hL, hy']⟩
  have hab : b * integerAut F L σ b = a := Subtype.ext he
  apply hns (residue O b)
  rw [← ha, ← hab, map_mul, (mem_inertia_iff F L σ).mp hi b, pow_two]

end Langlands.Endoscopy.Weighted.RootCharacter
