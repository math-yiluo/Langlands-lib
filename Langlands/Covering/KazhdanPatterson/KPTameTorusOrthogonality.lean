import Langlands.Covering.BrylinskiDeligne.LocalTorusCoverTame
import Langlands.Covering.KazhdanPatterson.CenterExponent
import Langlands.Covering.KazhdanPatterson.KPUnramifiedPrincipalSeriesStatement
import Langlands.Covering.KazhdanPatterson.TorusMaximalIsotropic
import Langlands.KTheory.HilbertNormResidueLocalLawsProof
import Langlands.LocalFactor.FML.Valuation

/-! # Tame orthogonality for the Kazhdan–Patterson inducing torus -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.ClassFieldTheory.Local (localUniformizer normalizedUnitOrder_eq_zero_iff)
open Langlands.Covering.BrylinskiDeligne.LocalTorusCover
  (orderHom mem_ker_orderHom orderHom_localUniformizer hilbertPairing_unit_iff)
open ValuativeRel

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private abbrev unitsAndPowers (d : ℕ) : Subgroup Fˣ :=
  FML.unitGroup F ⊔ (powMonoidHom (α := Fˣ) d).range

private theorem integral_units_eq_ker_order : FML.unitGroup F = (orderHom F).ker := by
  ext a
  change a ∈ (valuation F).valuationSubring.unitGroup ↔ a ∈ (orderHom F).ker
  rw [Valuation.mem_unitGroup_iff, mem_ker_orderHom, normalizedUnitOrder_eq_zero_iff]

private theorem mem_unitsAndPowers_iff (d : ℕ) (a : Fˣ) :
    a ∈ unitsAndPowers d ↔ (d : ℤ) ∣ (orderHom F a).toAdd := by
  unfold unitsAndPowers
  rw [integral_units_eq_ker_order]
  constructor
  · intro h
    obtain ⟨u, hu, _, ⟨b, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp h
    change (d : ℤ) ∣ (orderHom F (u * b ^ d)).toAdd
    rw [map_mul, MonoidHom.mem_ker.mp hu, one_mul, map_pow, toAdd_pow,
      nsmul_eq_mul]
    exact dvd_mul_right _ _
  · rintro ⟨k, hk⟩
    let b := localUniformizer F ^ k
    refine Subgroup.mem_sup.mpr ⟨a / b ^ d, ?_, b ^ d, ⟨b, rfl⟩, div_mul_cancel _ _⟩
    rw [MonoidHom.mem_ker, map_div, map_pow]
    apply div_eq_one.mpr
    apply Multiplicative.toAdd.injective
    simpa only [b, map_zpow, orderHom_localUniformizer, toAdd_pow,
      toAdd_zpow, toAdd_ofAdd, nsmul_eq_mul,
      zsmul_eq_mul, mul_one, Int.cast_id] using hk

private theorem dvd_mul_iff_div_gcd_dvd (n : ℕ) (hn : 0 < n) (m k : ℤ) :
    (n : ℤ) ∣ m * k ↔ (↑(n / Int.gcd (n : ℤ) m) : ℤ) ∣ k := by
  let g := Int.gcd (n : ℤ) m
  let e := n / g
  have hgn : g ∣ n := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (n : ℤ) m)
  have he : (e : ℤ) * (g : ℤ) = n := by exact_mod_cast Nat.div_mul_cancel hgn
  have hg : (g : ℤ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0) he.symm
  change (n : ℤ) ∣ m * k ↔ (e : ℤ) ∣ k
  constructor
  · intro h
    have hb : (g : ℤ) = (n : ℤ) * Int.gcdA (n : ℤ) m + m * Int.gcdB (n : ℤ) m :=
      Int.gcd_eq_gcd_ab (n : ℤ) m
    have hd : (n : ℤ) ∣ (g : ℤ) * k := by
      rw [hb, add_mul, mul_assoc (n : ℤ), mul_right_comm m]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left h _)
    obtain ⟨j, hj⟩ := hd
    refine ⟨j, mul_left_cancel₀ hg ?_⟩
    calc
      (g : ℤ) * k = n * j := hj
      _ = (g : ℤ) * ((e : ℤ) * j) := by rw [← he]; ring
  · rintro ⟨j, rfl⟩
    obtain ⟨q, hq⟩ : (g : ℤ) ∣ m := Int.gcd_dvd_right (n : ℤ) m
    refine ⟨q * j, ?_⟩
    rw [hq, ← he]
    ring

/-- The diagonal coordinates of the tame inducing subgroup of §I.1: the tuples `(δ tᵢ)` with
    `tᵢ ∈ 𝒪ˣ (Fˣ)ⁿ` and `δ ∈ 𝒪ˣ (Fˣ)ᵉ`, where `e = n / gcd(n, r - 1 + 2rc)`. -/
def kpTameDiagonalSubgroup (n r : ℕ) (c : ℤ) : Subgroup (Fin r → Fˣ) :=
  scalarPiSubgroup (FML.unitGroup F ⊔ (powMonoidHom n : Fˣ →* Fˣ).range)
    (FML.unitGroup F ⊔
      (powMonoidHom (n / n.gcd ((r : ℤ) - 1 + 2 * r * c).natAbs) : Fˣ →* Fˣ).range)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The tame inducing subgroup of the covered torus is the preimage of
    `kpTameDiagonalSubgroup` under the torus coordinates. -/
theorem kpTameInducingSubgroup_eq_comap {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (c : ℤ) :
    kpTameInducingSubgroup σ c = (kpTameDiagonalSubgroup n r c).comap (torusUnits σ) := rfl

/-- A tame diagonal tuple has a common order modulo `n`, and this order is killed by
`r - 1 + 2rc` modulo `n`. -/
theorem mem_kpTameDiagonalSubgroup_iff_order {n r : ℕ} [NeZero n] (c : ℤ)
    (t : Fin r → Fˣ) :
    t ∈ kpTameDiagonalSubgroup n r c ↔
      ∃ k : ℤ, (n : ℤ) ∣ ((r : ℤ) - 1 + 2 * r * c) * k ∧
        ∀ j, (n : ℤ) ∣ (orderHom F (t j)).toAdd - k := by
  let m := (r : ℤ) - 1 + 2 * r * c
  let e := scalarCenterExponent n r c
  change (∃ δ ∈ unitsAndPowers e, ∀ j, t j / δ ∈ unitsAndPowers n) ↔ _
  constructor
  · rintro ⟨δ, hδ, ht⟩
    refine ⟨(orderHom F δ).toAdd,
      (dvd_mul_iff_div_gcd_dvd n (NeZero.pos n) m _).mpr
        ((mem_unitsAndPowers_iff e δ).mp hδ), ?_⟩
    intro j
    simpa only [map_div, toAdd_div] using (mem_unitsAndPowers_iff n (t j / δ)).mp (ht j)
  · rintro ⟨k, hk, ht⟩
    let δ := localUniformizer F ^ k
    have hδ : (orderHom F δ).toAdd = k := by
      simp only [δ, map_zpow, orderHom_localUniformizer, toAdd_zpow, toAdd_ofAdd,
        zsmul_eq_mul, mul_one, Int.cast_id]
    refine ⟨δ, (mem_unitsAndPowers_iff e δ).mpr ?_, fun j =>
      (mem_unitsAndPowers_iff n (t j / δ)).mpr ?_⟩
    · rw [hδ]
      exact (dvd_mul_iff_div_gcd_dvd n (NeZero.pos n) m k).mp hk
    · simpa only [map_div, toAdd_div, hδ] using ht j

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

include hH in
private theorem tame_unit_test (hn : (n : 𝓀[F]) ≠ 0) (a : Fˣ) :
    (∀ u ∈ FML.unitGroup F, H a u = 1) ↔ a ∈ unitsAndPowers n := by
  rw [mem_unitsAndPowers_iff, integral_units_eq_ker_order]
  have he := hilbertPairing_unit_iff hζ hn a
  change (∀ u ∈ (orderHom F).ker, KTheory.hilbertNormResiduePairing hζ a u = 1) ↔ _ at he
  rcases hH with h | h
  · rw [h]
    exact he
  · rw [h]
    simpa only [MonoidHom.inv_apply, inv_eq_one] using he

include hH in
private theorem hilbert_interchange (a b : Fˣ) : H b a = (H a b)⁻¹ := by
  have h : KTheory.hilbertNormResiduePairing hζ b a =
      (KTheory.hilbertNormResiduePairing hζ a b)⁻¹ := by
    rw [KTheory.hilbertNormResiduePairing_apply, KTheory.hilbertNormResiduePairing_apply]
    exact eq_inv_of_mul_eq_one_right (KTheory.hilbertNormResidue_mul_swap hζ a b)
  rcases hH with hH | hH
  · rwa [hH]
  · rw [hH]
    exact congrArg Inv.inv h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
private theorem coefficient_pow (a : rootsOfUnity n F) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)

include hH in
private theorem tame_orthogonal_unitsAndPowers (hn : (n : 𝓀[F]) ≠ 0) (a : Fˣ) :
    a ∈ unitsAndPowers n ↔ ∀ x ∈ unitsAndPowers n, H a x = 1 := by
  constructor
  · intro ha x hx
    obtain ⟨u, hu, _, ⟨v, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hx
    change H a (u * v ^ n) = 1
    rw [map_mul, map_pow, (tame_unit_test hζ H hH hn a).mpr ha u hu,
      coefficient_pow, mul_one]
  · intro ha
    exact (tame_unit_test hζ H hH hn a).mp fun u hu => ha u (Subgroup.mem_sup_left hu)

include hH in
private theorem maximal_isotropic_unitsAndPowers (hn : (n : 𝓀[F]) ≠ 0) (r : ℕ) (c : ℤ) :
    Maximal (IsTorusIsotropic H c) (scalarPiSubgroup (r := r) (unitsAndPowers n)
      (unitsAndPowers (scalarCenterExponent n r c))) := by
  let m := (r : ℤ) - 1 + 2 * r * c
  let e := scalarCenterExponent n r c
  have h₁ := tame_orthogonal_unitsAndPowers hζ H hH hn
  have hfirst (a : Fˣ) : (∀ x ∈ unitsAndPowers n, H a x ^ m = 1) ↔ a ∈ unitsAndPowers e := by
    calc
      _ ↔ ∀ x ∈ unitsAndPowers n, H (a ^ m) x = 1 := by
        have he (x : Fˣ) : H (a ^ m) x = H a x ^ m := map_zpow (H.flip x) a m
        simp only [he]
      _ ↔ a ^ m ∈ unitsAndPowers n := (h₁ (a ^ m)).symm
      _ ↔ (n : ℤ) ∣ m * (orderHom F a).toAdd := by
        rw [mem_unitsAndPowers_iff, map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_id]
      _ ↔ (e : ℤ) ∣ (orderHom F a).toAdd := dvd_mul_iff_div_gcd_dvd n (NeZero.pos n) m _
      _ ↔ a ∈ unitsAndPowers e := (mem_unitsAndPowers_iff e a).symm
  have hd : (n : ℤ) ∣ m * (e : ℤ) :=
    (dvd_mul_iff_div_gcd_dvd n (NeZero.pos n) m (e : ℤ)).mpr dvd_rfl
  have hh (a v : Fˣ) : H a v ^ (m * (e : ℤ)) = 1 := by
    obtain ⟨k, hk⟩ := hd
    rw [hk, zpow_mul, zpow_natCast, coefficient_pow, one_zpow]
  apply maximal_isTorusIsotropic_scalarPiSubgroup H (hilbert_interchange hζ H hH) c h₁
  intro a
  change a ∈ unitsAndPowers e ↔
    (∀ x ∈ unitsAndPowers n, H a x ^ m = 1) ∧
      ∀ x ∈ unitsAndPowers e, H a x ^ ((r : ℤ) * m) = 1
  refine ⟨fun ha => ⟨(hfirst a).mpr ha, ?_⟩, fun ha => (hfirst a).mp ha.1⟩
  intro x hx
  obtain ⟨u, hu, _, ⟨v, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hx
  have hu' := (hfirst a).mpr ha u (Subgroup.mem_sup_left hu)
  have hv : H a (v ^ e) ^ m = 1 := by
    rw [map_pow, ← zpow_natCast, ← zpow_mul, mul_comm (e : ℤ)]
    exact hh a v
  change H a (u * v ^ e) ^ ((r : ℤ) * m) = 1
  rw [mul_comm (r : ℤ) m, zpow_mul, map_mul, mul_zpow, hu', hv, mul_one, one_zpow]

include hH in
/-- Kazhdan–Patterson, Proposition 0.3.1, for the tame subgroups of §I.1: the diagonal
    subgroup `kpTameDiagonalSubgroup n r c` is maximal isotropic for the
    Kazhdan–Patterson torus commutator. -/
theorem kp_tame_diagonal_maximal_isotropic (hn : (n : 𝓀[F]) ≠ 0) (r : ℕ) (c : ℤ) :
    Maximal (IsTorusIsotropic H c) (kpTameDiagonalSubgroup (F := F) n r c) :=
  maximal_isotropic_unitsAndPowers hζ H hH hn r c

end Langlands.KazhdanPatterson
