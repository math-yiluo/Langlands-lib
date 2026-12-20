import Langlands.Endoscopy.Weighted.RootFactorVariation
import Langlands.Topology.ComplexCharacterExtension
import Langlands.Shimura.ProPLevels
import Mathlib.Algebra.GroupWithZero.WithZero

/-! # Tame extensions of the quadratic characters for symmetric roots -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
namespace RootCharacter
open Filter _root_.Topology
open scoped Classical

variable {L : Type*} [NormedField L]

/-- Extend a multiplicative character to the whole field with value zero at zero. -/
def atZero (χ : Lˣ →* ℂˣ) : L →*₀ ℂ :=
  (WithZero.lift' (Units.coeHom ℂ |>.comp χ)).comp
    WithZero.withZeroUnitsEquiv.symm.toMonoidWithZeroHom

theorem atZero_apply (χ : Lˣ →* ℂˣ) (x : Lˣ) : atZero χ x = χ x := by
  unfold atZero
  rw [MonoidWithZeroHom.comp_apply, MulEquiv.toMonoidWithZeroHom_apply,
    WithZero.withZeroUnitsEquiv_symm_apply_coe]
  rfl

/-- Extend a character of a subgroup while killing a specified subgroup
on which its restriction is trivial. -/
theorem extend_killing {G : Type*} [CommGroup G] (H N : Subgroup G) (η : H →* ℂˣ)
    (hη : ∀ x : H, (x : G) ∈ N → η x = 1) :
    ∃ χ : G →* ℂˣ, (∀ x : H, χ x = η x) ∧ ∀ u ∈ N, χ u = 1 := by
  let f := (QuotientGroup.mk' N).comp H.subtype
  have hk : f.rangeRestrict.ker ≤ η.ker := by
    intro x hx
    apply hη
    apply (QuotientGroup.eq_one_iff _).mp
    exact congrArg Subtype.val (show f.rangeRestrict x = 1 from hx)
  let g := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨η, hk⟩
  obtain ⟨ψ, hψ⟩ := Langlands.Topology.exists_complex_character_extension f.range.subtype
    Subtype.val_injective g
  refine ⟨ψ.comp (QuotientGroup.mk' N), fun x => ?_, fun u hu => ?_⟩
  · change (ψ.comp f.range.subtype) (f.rangeRestrict x) = η x
    rw [hψ]
    exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  · rw [MonoidHom.comp_apply, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr hu,
      map_one]

variable [IsUltrametricDist L]

private theorem norm_eq_one {x : L} (hx : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have h : ‖x - 1‖ < ‖(1 : L)‖ := by simpa using hx
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [max_eq_right h.le, sub_add_cancel, norm_one] at e

/-- Principal units for the norm on the root field. -/
def principal (L : Type*) [NormedField L] [IsUltrametricDist L] : Subgroup Lˣ where
  carrier := {u | ‖(u : L) - 1‖ < 1}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change ‖(x : L) - 1‖ < 1 at hx
    change ‖(y : L) - 1‖ < 1 at hy
    change ‖(x : L) * y - 1‖ < 1
    rw [show (x : L) * y - 1 = x * ((y : L) - 1) + ((x : L) - 1) by ring]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    rw [norm_mul, norm_eq_one hx, one_mul]
    exact max_lt hy hx
  inv_mem' {x} hx := by
    change ‖(x : L) - 1‖ < 1 at hx
    change ‖((x⁻¹ : Lˣ) : L) - 1‖ < 1
    rw [show ((x⁻¹ : Lˣ) : L) - 1 = -(((x⁻¹ : Lˣ) : L) * ((x : L) - 1)) by
      rw [mul_sub, mul_one, Units.inv_mul]; abel]
    rwa [norm_neg, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_eq_one hx, inv_one, one_mul]

theorem isOpen_principal : IsOpen (principal L : Set Lˣ) :=
  isOpen_lt (f := fun x : Lˣ => ‖(x : L) - 1‖) (g := fun _ => 1)
    (Units.continuous_val.sub continuous_const).norm continuous_const

variable {p : ℕ} [Fact p.Prime]

/-- A continuous quadratic character on any subgroup kills its principal units
when the residue characteristic is odd. -/
theorem quadratic_principal (hp : ‖(p : L)‖ < 1) (ho : 2 < p) (H : Subgroup Lˣ)
    (η : H →* ℂˣ) (hc : Continuous η) (hs : ∀ x, η x ^ 2 = 1) (x : H)
    (hx : (x : Lˣ) ∈ principal L) : η x = 1 := by
  have ht : Tendsto (fun k : ℕ => x ^ p ^ k) atTop (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    apply Units.isEmbedding_val₀.isInducing.tendsto_nhds_iff.mpr
    simpa only [Function.comp_def, Subgroup.coe_pow, Units.val_pow_eq_pow_val,
      Subgroup.coe_one, Units.val_one] using
      Shimura.PrincipalUnits.tendsto_pow_pow (norm_one (α := L)).le hp
        (show ‖((x : Lˣ) : L) - 1‖ < 1 from hx)
  have hlim := (hc.tendsto 1).comp ht
  have he (k : ℕ) : η (x ^ p ^ k) = η x := by
    obtain ⟨n, hn⟩ : Odd (p ^ k) := ((Fact.out : p.Prime).odd_of_ne_two ho.ne').pow
    rw [hn, map_pow, pow_add, pow_mul, hs, one_pow, one_mul, pow_one]
  rw [map_one, show η ∘ (fun k : ℕ => x ^ p ^ k) = fun _ => η x from funext he] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Units of the valuation ring viewed inside the field's multiplicative group. -/
def normUnits (L : Type*) [NormedField L] : Subgroup Lˣ where
  carrier := {x | ‖(x : L)‖ = 1}
  one_mem' := norm_one
  mul_mem' {x y} hx hy := by
    change ‖(x : L)‖ = 1 at hx
    change ‖(y : L)‖ = 1 at hy
    change ‖(x : L) * y‖ = 1
    rw [norm_mul, hx, hy, one_mul]
  inv_mem' {x} hx := by
    change ‖(x : L)‖ = 1 at hx
    change ‖((x⁻¹ : Lˣ) : L)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, hx, inv_one]

theorem exists_tame (hp : ‖(p : L)‖ < 1) (ho : 2 < p) (H : Subgroup Lˣ)
    (η : H →* ℂˣ) (hc : Continuous η) (hs : ∀ x, η x ^ 2 = 1) :
    ∃ χ : Lˣ →* ℂˣ, Continuous χ ∧ TameRootCharacter (atZero χ) ∧ (∀ x : H, χ x = η x) ∧
      ((∀ u : L, ‖u‖ = 1 → atZero χ u = 1) ↔ ∀ x : H, ‖(x.val : L)‖ = 1 → η x = 1) := by
  let N := if ∀ x : H, ‖(x.val : L)‖ = 1 → η x = 1 then normUnits L else principal L
  have hN : principal L ≤ N := by
    unfold N
    split
    · exact fun _ h => norm_eq_one h
    · exact le_rfl
  have hη : ∀ x : H, (x : Lˣ) ∈ N → η x = 1 := by
    unfold N
    split
    · exact ‹∀ x : H, ‖(x.val : L)‖ = 1 → η x = 1›
    · exact quadratic_principal hp ho H η hc hs
  obtain ⟨χ, he, hk⟩ := extend_killing H N η hη
  have hh (x : L) (hx : ‖x‖ = 1) (h : ∀ u : Lˣ, (u : L) = x → u ∈ N) : atZero χ x = 1 := by
    have hx0 : x ≠ 0 := norm_pos_iff.mp (by rw [hx]; exact zero_lt_one)
    let u := Units.mk0 x hx0
    change atZero χ u = 1
    rw [atZero_apply, hk u (h u rfl), Units.val_one]
  refine ⟨χ, Langlands.Topology.continuous_monoidHom_of_open_subgroup _
    isOpen_principal χ ?_, ?_, he, ?_⟩
  · rw [show χ.comp (principal L).subtype = 1 from MonoidHom.ext fun x => hk _ (hN x.property)]
    exact continuous_const
  · intro x hx
    apply hh x (norm_eq_one hx)
    rintro u rfl
    exact hN hx
  constructor
  · intro h x hx
    have e := h x.val hx
    rw [atZero_apply, he] at e
    exact Units.ext e
  · intro h u hu
    apply hh u hu
    rintro x rfl
    rw [show N = normUnits L from ite_eq_left h]
    exact hu

variable (τ : L ≃+* L)

/-- The nonzero elements of the fixed field, as a subgroup. -/
def fixedUnits : Subgroup Lˣ where
  carrier := {u | τ (u : L) = u}
  one_mem' := map_one τ
  mul_mem' {x y} hx hy := by
    change τ (x : L) = x at hx
    change τ (y : L) = y at hy
    change τ ((x : L) * y) = x * (y : L)
    rw [map_mul, hx, hy]
  inv_mem' {x} hx := by
    change τ (x : L) = x at hx
    change τ ((x⁻¹ : Lˣ) : L) = _
    rw [Units.val_inv_eq_inv_val, map_inv₀, hx]

variable (hτ : Function.Involutive τ)

/-- The quadratic norm written on nonzero elements. -/
def relativeNorm : Lˣ →* fixedUnits τ where
  toFun x := ⟨x * Units.map τ.toMonoidHom x, by
    change τ ((x : L) * τ x) = x * τ x
    rw [map_mul, hτ x, mul_comm]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_mul_mul_comm])

omit [IsUltrametricDist L] in
theorem relativeNorm_fixed (x : fixedUnits τ) : relativeNorm τ hτ x = x ^ 2 := by
  apply Subtype.ext
  apply Units.ext
  change (x.val : L) * τ x.val = ((x.val ^ 2 : Lˣ) : L)
  rw [show τ x.val = x.val from x.property, Units.val_pow_eq_pow_val, pow_two]

/-- A continuous character of the fixed multiplicative subgroup trivial on norms
admits a continuous tame extension inverted by the field involution. -/
theorem exists_tame_of_norm (hp : ‖(p : L)‖ < 1) (ho : 2 < p)
    (η : fixedUnits τ →* ℂˣ) (hc : Continuous η) (hn : ∀ x, η (relativeNorm τ hτ x) = 1) :
    ∃ χ : Lˣ →* ℂˣ, Continuous χ ∧ TameRootCharacter (atZero χ) ∧
      (∀ x : fixedUnits τ, χ x = η x) ∧
      ((∀ u : L, ‖u‖ = 1 → atZero χ u = 1) ↔ ∀ x : fixedUnits τ, ‖(x.val : L)‖ = 1 → η x = 1) ∧
      ∀ z, atZero χ (τ z) = (atZero χ z)⁻¹ := by
  have hs (x : fixedUnits τ) : η x ^ 2 = 1 := by
    rw [← map_pow, ← relativeNorm_fixed τ hτ x, hn]
  obtain ⟨χ, hcont, ht, he, hu⟩ := exists_tame hp ho (fixedUnits τ) η hc hs
  refine ⟨χ, hcont, ht, he, hu, fun z => ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  let u := Units.mk0 z hz
  have hm : χ (u * Units.map τ.toMonoidHom u) = 1 := (he (relativeNorm τ hτ u)).trans (hn u)
  rw [map_mul] at hm
  change atZero χ (Units.map τ.toMonoidHom u) = (atZero χ u)⁻¹
  rw [atZero_apply, atZero_apply, eq_inv_of_mul_eq_one_right hm, Units.val_inv_eq_inv_val]

end RootCharacter
end Langlands.Endoscopy.Weighted
