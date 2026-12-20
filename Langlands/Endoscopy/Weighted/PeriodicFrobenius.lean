import Langlands.Endoscopy.Weighted.UnramifiedCocycle
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.ZMod.Basic

/-! # Frobenius on the group of periodic points -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Function

variable {Γ Q : Type*} [Group Γ] [TopologicalSpace Γ] [Group Q]

/-- The periodic points of an endomorphism form a subgroup, even for a
noncommutative group and a noninvertible endomorphism. -/
def periodicSubgroup (F : Monoid.End Q) : Subgroup Q where
  carrier := periodicPts F
  one_mem' := mk_mem_periodicPts (n := 1) Nat.one_pos (map_one F)
  mul_mem' := by
    intro x y hx hy
    obtain ⟨m, hm, h⟩ := mem_periodicPts.mp hx
    obtain ⟨n, hn, k⟩ := mem_periodicPts.mp hy
    refine mk_mem_periodicPts (Nat.mul_pos hm hn) ?_
    change (F ^ (m * n)) (x * y) = x * y
    rw [map_mul, Monoid.End.coe_pow, (h.mul_const n).eq, (k.const_mul m).eq]
  inv_mem' := by
    intro x hx
    obtain ⟨n, hn, h⟩ := mem_periodicPts.mp hx
    refine mk_mem_periodicPts hn ?_
    change (F ^ n) x⁻¹ = x⁻¹
    rw [map_inv, Monoid.End.coe_pow, h.eq]

/-- Arithmetic degree modulo every positive integer. Compatibility between
different moduli follows from the common dense set of Frobenius powers times inertia. -/
structure FrobeniusDegrees (Γ : Type*) [Group Γ] [TopologicalSpace Γ] where
  inertia : Subgroup Γ
  φ : Γ
  dense : Dense {σ : Γ | ∃ n : ℕ, ∃ i ∈ inertia, σ = φ ^ n * i}
  degree : ∀ m : ℕ, 0 < m → Γ → ZMod m
  lc : ∀ m h, IsLocallyConstant (degree m h)
  add : ∀ m h σ τ, degree m h (σ * τ) = degree m h σ + degree m h τ
  powers : ∀ m h (n : ℕ) i, i ∈ inertia → degree m h (φ ^ n * i) = n

namespace FrobeniusDegrees
variable (D : FrobeniusDegrees Γ) (F : Monoid.End Q)

private theorem period (x : periodicSubgroup F) : 0 < minimalPeriod F x.val :=
  minimalPeriod_pos_of_mem_periodicPts x.property

/-- Evaluate a profinite power of Frobenius on a periodic point. -/
def apply (σ : Γ) (x : periodicSubgroup F) : periodicSubgroup F :=
  ⟨F^[(D.degree _ (period F x) σ).val] x.val,
    mk_mem_periodicPts (period F x) ((isPeriodicPt_minimalPeriod F x.val).apply_iterate _)⟩

theorem apply_lc (x : periodicSubgroup F) : IsLocallyConstant (fun σ => D.apply F σ x) :=
  (D.lc _ (period F x)).comp fun a =>
    (⟨F^[a.val] x.val,
     mk_mem_periodicPts (period F x) ((isPeriodicPt_minimalPeriod F x.val).apply_iterate _)⟩ :
        periodicSubgroup F)

theorem apply_power (n : ℕ) {i : Γ} (hi : i ∈ D.inertia) (x : periodicSubgroup F) :
    (D.apply F (D.φ ^ n * i) x).val = (F ^ n) x.val := by
  change F^[(D.degree _ (period F x) _).val] x.val = _
  rw [D.powers _ _ n i hi, ZMod.val_natCast, iterate_mod_minimalPeriod_eq, Monoid.End.coe_pow]

/-- Any positive period can be used for evaluation. -/
theorem apply_eq (σ : Γ) (x : periodicSubgroup F) {m : ℕ} (hm : 0 < m)
    (hx : (F ^ m) x.val = x.val) :
    (D.apply F σ x).val = (F ^ (D.degree m hm σ).val) x.val := by
  obtain ⟨τ, ⟨hτ, hτ'⟩, n, i, hi, he⟩ := D.dense.inter_open_nonempty _
    (((D.apply_lc F x).isOpen_fiber (D.apply F σ x)).inter
      ((D.lc m hm).isOpen_fiber (D.degree m hm σ))) ⟨σ, rfl, rfl⟩
  change D.apply F τ x = D.apply F σ x at hτ
  change D.degree m hm τ = D.degree m hm σ at hτ'
  rw [← hτ, ← hτ', he, D.apply_power F n hi, D.powers _ _ n i hi, ZMod.val_natCast]
  exact ((show IsPeriodicPt F m x.val from hx).iterate_mod_apply n).symm

theorem apply_mul (σ : Γ) (x y : periodicSubgroup F) :
    D.apply F σ (x * y) = D.apply F σ x * D.apply F σ y := by
  obtain ⟨m, hm, hx⟩ := mem_periodicPts.mp (show x.val ∈ periodicPts F from x.property)
  obtain ⟨n, hn, hy⟩ := mem_periodicPts.mp (show y.val ∈ periodicPts F from y.property)
  have h := Nat.mul_pos hm hn
  have hxy : (F ^ (m * n)) (x * y : periodicSubgroup F).val = (x * y : periodicSubgroup F).val := by
    rw [Subgroup.coe_mul, map_mul, Monoid.End.coe_pow, (hx.mul_const n).eq, (hy.const_mul m).eq]
  apply Subtype.ext
  rw [Subgroup.coe_mul, D.apply_eq F σ _ h hxy, D.apply_eq F σ x h (hx.mul_const n).eq,
    D.apply_eq F σ y h (hy.const_mul m).eq, Subgroup.coe_mul, map_mul]

theorem apply_comp (σ τ : Γ) (x : periodicSubgroup F) :
    D.apply F (σ * τ) x = D.apply F σ (D.apply F τ x) := by
  obtain ⟨m, hm, hx⟩ := mem_periodicPts.mp (show x.val ∈ periodicPts F from x.property)
  have : NeZero m := ⟨hm.ne'⟩
  have ht : (F ^ m) (D.apply F τ x).val = (D.apply F τ x).val :=
    (hx.apply_iterate (D.degree _ (period F x) τ).val).eq
  apply Subtype.ext
  rw [D.apply_eq F (σ * τ) x hm hx.eq, D.apply_eq F σ _ hm ht, D.apply_eq F τ x hm hx.eq,
    D.add, ZMod.val_add, Monoid.End.coe_pow, hx.iterate_mod_apply, iterate_add_apply]
  rfl

theorem apply_inert {i : Γ} (hi : i ∈ D.inertia) (x : periodicSubgroup F) :
    D.apply F i x = x := by
  apply Subtype.ext
  have h := D.apply_power F 0 hi x
  rw [pow_zero, one_mul, pow_zero] at h
  exact h

theorem apply_one (x : periodicSubgroup F) : D.apply F 1 x = x :=
  D.apply_inert F D.inertia.one_mem x

/-- The unramified action on periodic points with the tautological embedding. -/
def integral : IntegralFrobenius Γ (periodicSubgroup F) F where
  act :=
    { toFun := fun σ =>
        { toFun := D.apply F σ
          invFun := D.apply F σ⁻¹
          left_inv := fun x => by rw [← D.apply_comp, inv_mul_cancel, D.apply_one]
          right_inv := fun x => by rw [← D.apply_comp, mul_inv_cancel, D.apply_one]
          map_mul' := D.apply_mul F σ }
      map_one' := MulEquiv.ext (D.apply_one F)
      map_mul' := fun σ τ => MulEquiv.ext (D.apply_comp F σ τ) }
  inertia := D.inertia
  φ := D.φ
  dense := D.dense
  inert := fun _ hi => D.apply_inert F hi
  lc := D.apply_lc F
  embed := (periodicSubgroup F).subtype
  injective := Subtype.val_injective
  frobenius := fun a => by
    have h := D.apply_power F 1 D.inertia.one_mem a
    rw [pow_one, mul_one, pow_one] at h
    exact h
  periodic := fun b _ hn h => ⟨⟨b, mk_mem_periodicPts hn h⟩, rfl⟩

end FrobeniusDegrees
end Langlands.Endoscopy.Weighted
