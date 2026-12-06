import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension
import Langlands.Covering.KazhdanPatterson.KPWhittakerOrbitQuotient

/-! # Tame torus cosets for the Kazhdan–Patterson Whittaker calculation -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape (singletons)
open Langlands.ClassFieldTheory.Local (localUniformizer)
open Langlands.Covering.BrylinskiDeligne.LocalTorusCover (orderHom orderHom_localUniformizer)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n r : ℕ} [NeZero n] (c : ℤ)

/-- Coordinatewise normalized order on the diagonal torus. -/
def kpDiagonalOrder (t : Fin r → Fˣ) : Fin r → ℤ :=
  fun i => (orderHom F (t i)).toAdd

private theorem kpDiagonalOrder_surjective :
    Function.Surjective (kpDiagonalOrder (F := F) (r := r)) := by
  intro x
  refine ⟨fun i => localUniformizer F ^ x i, ?_⟩
  funext i
  simp only [kpDiagonalOrder, map_zpow, orderHom_localUniformizer, toAdd_zpow,
    toAdd_ofAdd, zsmul_eq_mul, mul_one, Int.cast_id]

omit [NeZero n] in
private theorem dvd_sum_sub_const (x : Fin r → ℤ) (k : ℤ)
    (h : ∀ i, (n : ℤ) ∣ x i - k) :
    (n : ℤ) ∣ (∑ i, x i) - (r : ℤ) * k := by
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] using Finset.dvd_sum (s := Finset.univ) (fun i _ => h i)

/-- The tame diagonal subgroup is the inverse image of the Whittaker lattice by normalized
order. -/
theorem mem_kpTameDiagonalSubgroup_iff_lattice (t : Fin r → Fˣ) :
    t ∈ kpTameDiagonalSubgroup n r c ↔ kpDiagonalOrder t ∈ kpWhittakerLattice r n c := by
  rw [mem_kpTameDiagonalSubgroup_iff_order, mem_kpWhittakerLattice]
  let x := kpDiagonalOrder t
  let d := 2 * c + 1
  let m := (r : ℤ) - 1 + 2 * r * c
  have hm : m = (r : ℤ) * d - 1 := by dsimp [m, d]; ring
  change (∃ k : ℤ, (n : ℤ) ∣ m * k ∧ ∀ j, (n : ℤ) ∣ x j - k) ↔
    ∀ j, (n : ℤ) ∣ x j - d * ∑ i, x i
  constructor
  · rintro ⟨k, hk, hx⟩ j
    have hs := dvd_sum_sub_const x k hx
    convert dvd_sub (dvd_sub (hx j) (dvd_mul_of_dvd_right hs d)) hk using 1
    rw [hm]
    ring
  · intro hx
    let k := d * ∑ i, x i
    refine ⟨k, ?_, hx⟩
    have hs := dvd_sum_sub_const x k hx
    convert dvd_mul_of_dvd_right hs (-d) using 1
    rw [hm]
    dsimp [k]
    ring

variable (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

private theorem kpTameTorusOrder_class_eq_iff (a b : leviPreimage (singletons r) σ) :
    kpWhittakerLatticeClass r n c (kpDiagonalOrder (torusUnits σ a)) =
      kpWhittakerLatticeClass r n c (kpDiagonalOrder (torusUnits σ b)) ↔
        a⁻¹ * b ∈ kpTameInducingSubgroup σ c := by
  rw [kpWhittakerLatticeClass_eq_iff, kpTameInducingSubgroup_eq_comap, Subgroup.mem_comap,
    mem_kpTameDiagonalSubgroup_iff_lattice]
  have h : kpDiagonalOrder (torusUnits σ (a⁻¹ * b)) =
      kpDiagonalOrder (torusUnits σ b) - kpDiagonalOrder (torusUnits σ a) := by
    funext i
    simp only [kpDiagonalOrder, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply,
      toAdd_mul, toAdd_inv, Pi.sub_apply]
    abel
  rw [h]

/-- The order map identifies tame torus cosets with the lattice classes that index
the Kazhdan–Patterson dot action. -/
def kpWhittakerTameTorusQuotientEquiv :
    (leviPreimage (singletons r) σ ⧸ kpTameInducingSubgroup σ c) ≃
      KPWhittakerLatticeQuotient r n c :=
  Equiv.ofBijective
    (Quotient.lift (fun a => kpWhittakerLatticeClass r n c (kpDiagonalOrder (torusUnits σ a)))
      (fun a b h =>
        (kpTameTorusOrder_class_eq_iff c σ a b).mpr (QuotientGroup.eq.mp (Quotient.sound h)))) (by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b fun x y h => QuotientGroup.eq.mpr ?_
      exact (kpTameTorusOrder_class_eq_iff c σ x y).mp h
    · intro a
      obtain ⟨x, rfl⟩ := kpWhittakerLatticeClass_surjective a
      obtain ⟨t, rfl⟩ := kpDiagonalOrder_surjective (F := F) x
      exact ⟨QuotientGroup.mk (torusSection σ t), by
        change kpWhittakerLatticeClass r n c (kpDiagonalOrder (torusUnits σ (torusSection σ t))) = _
        rw [torusUnits_torusSection]⟩)

@[simp] theorem kpWhittakerTameTorusQuotientEquiv_mk (a : leviPreimage (singletons r) σ) :
    kpWhittakerTameTorusQuotientEquiv c σ (QuotientGroup.mk a) =
      kpWhittakerLatticeClass r n c (kpDiagonalOrder (torusUnits σ a)) := rfl

end Langlands.KazhdanPatterson
