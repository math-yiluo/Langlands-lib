import Langlands.Covering.KazhdanPatterson.TorusRadical

/-!
# Maximal isotropic subgroups of the diagonal group

Kazhdan–Patterson, *Metaplectic forms*, §0.3, Proposition 0.3.1: for a skew-symmetric pairing
`H` on a commutative group `U` and subgroups `Γ₁`, `Γ₂` of `U` satisfying the two
self-orthogonality conditions of the proposition, the subgroup of tuples `(δ t_j)_j` with
`δ ∈ Γ₂` and `t_j ∈ Γ₁` is a maximal isotropic subgroup of `U^r` for the commutator pairing
`torusCommutatorPairing H c`.
-/

universe u v

namespace Langlands.KazhdanPatterson

variable {r : ℕ} {U : Type u} {A : Type v} [CommGroup U] [CommGroup A]

/-- Kazhdan–Patterson, Proposition 0.3.1: for subgroups `Γ₁` and `Γ₂` of `U`, the subgroup of
`U^r` of tuples `(δ t_j)_j` with `δ ∈ Γ₂` and every `t_j ∈ Γ₁`. -/
def scalarPiSubgroup (Γ₁ Γ₂ : Subgroup U) : Subgroup (Fin r → U) where
  carrier := {g | ∃ δ ∈ Γ₂, ∀ j, g j / δ ∈ Γ₁}
  one_mem' := ⟨1, Γ₂.one_mem, fun j => by rw [Pi.one_apply, div_one]; exact Γ₁.one_mem⟩
  mul_mem' := by
    rintro g g' ⟨δ, hδ, hg⟩ ⟨δ', hδ', hg'⟩
    refine ⟨δ * δ', Γ₂.mul_mem hδ hδ', fun j => ?_⟩
    rw [Pi.mul_apply, mul_div_mul_comm]
    exact Γ₁.mul_mem (hg j) (hg' j)
  inv_mem' := by
    rintro g ⟨δ, hδ, hg⟩
    refine ⟨δ⁻¹, Γ₂.inv_mem hδ, fun j => ?_⟩
    rw [Pi.inv_apply, inv_div_inv, ← inv_div]
    exact Γ₁.inv_mem (hg j)

theorem mem_scalarPiSubgroup {Γ₁ Γ₂ : Subgroup U} {g : Fin r → U} :
    g ∈ scalarPiSubgroup Γ₁ Γ₂ ↔ ∃ δ ∈ Γ₂, ∀ j, g j / δ ∈ Γ₁ := Iff.rfl

/-- Tuples with all coordinates in `Γ₁` lie in `scalarPiSubgroup Γ₁ Γ₂`. -/
theorem pi_mem_scalarPiSubgroup {Γ₁ Γ₂ : Subgroup U} {t : Fin r → U} (ht : ∀ j, t j ∈ Γ₁) :
    t ∈ scalarPiSubgroup Γ₁ Γ₂ :=
  ⟨1, Γ₂.one_mem, fun j => by rw [div_one]; exact ht j⟩

/-- Constant tuples `(δ, …, δ)` with `δ ∈ Γ₂` lie in `scalarPiSubgroup Γ₁ Γ₂`. -/
theorem const_mem_scalarPiSubgroup {Γ₁ Γ₂ : Subgroup U} {δ : U} (hδ : δ ∈ Γ₂) :
    (fun _ => δ : Fin r → U) ∈ scalarPiSubgroup Γ₁ Γ₂ :=
  ⟨δ, hδ, fun j => by rw [div_self']; exact Γ₁.one_mem⟩

theorem diagonalDeterminant_const (δ : U) :
    diagonalDeterminant (fun _ : Fin r => δ) = δ ^ r := by
  rw [diagonalDeterminant_apply, Fin.prod_const]

section Commutator

variable (H : U →* U →* A) (hskew : ∀ a b, H b a = (H a b)⁻¹) (c : ℤ)
include hskew

/-- The commutator pairing against a constant tuple:
`{g, (δ, …, δ)} = H(det g, δ)^{r - 1 + 2rc}` (Kazhdan–Patterson, proof of Proposition 0.3.1). -/
theorem torusCommutatorPairing_const_right (g : Fin r → U) (δ : U) :
    torusCommutatorPairing H c g (fun _ => δ) =
      H (diagonalDeterminant g) δ ^ ((r : ℤ) - 1 + 2 * r * c) := by
  have hprod : ∏ i, H (g i) δ = H (diagonalDeterminant g) δ := by
    rw [diagonalDeterminant_apply, ← MonoidHom.finsetProd_apply, ← map_prod]
  have hpow : H (diagonalDeterminant g) (δ ^ r) = H (diagonalDeterminant g) δ ^ r :=
    map_pow _ _ _
  rw [torusCommutatorPairing_eq H hskew, diagonalDeterminant_const, hprod, hpow,
    ← zpow_natCast, ← zpow_mul, div_eq_mul_inv, ← zpow_neg_one, ← zpow_add]
  congr 1
  ring

/-- `{(δ, …, δ), g} = H(δ, det g)^{r - 1 + 2rc}`. -/
theorem torusCommutatorPairing_const_left (g : Fin r → U) (δ : U) :
    torusCommutatorPairing H c (fun _ => δ) g =
      H δ (diagonalDeterminant g) ^ ((r : ℤ) - 1 + 2 * r * c) := by
  rw [torusCommutatorPairing_apply, ← inv_div, ← torusCommutatorPairing_apply,
    torusCommutatorPairing_const_right H hskew, hskew (diagonalDeterminant g) δ, inv_zpow]

/-- The commutator pairing vanishes on tuples with coordinates in a subgroup on which `H` is
trivial. -/
theorem torusCommutatorPairing_eq_one_of_forall_mem {Γ₁ : Subgroup U}
    (h₁ : ∀ x ∈ Γ₁, ∀ y ∈ Γ₁, H x y = 1) {t t' : Fin r → U}
    (ht : ∀ j, t j ∈ Γ₁) (ht' : ∀ j, t' j ∈ Γ₁) :
    torusCommutatorPairing H c t t' = 1 := by
  have hdet : ∀ s : Fin r → U, (∀ j, s j ∈ Γ₁) → diagonalDeterminant s ∈ Γ₁ := fun s hs => by
    rw [diagonalDeterminant_apply]
    exact Γ₁.prod_mem fun j _ => hs j
  rw [torusCommutatorPairing_eq H hskew, h₁ _ (hdet t ht) _ (hdet t' ht'), one_zpow, one_div,
    Finset.prod_eq_one fun j _ => h₁ _ (ht j) _ (ht' j), inv_one]

/-- Kazhdan–Patterson, Proposition 0.3.1, isotropy: if `H` is trivial on `Γ₁ × Γ₁`,
`H(δ, Γ₁)^{r-1+2rc} = 1` and `H(δ, Γ₂)^{r(r-1+2rc)} = 1` for `δ ∈ Γ₂`, then
`scalarPiSubgroup Γ₁ Γ₂` is isotropic. -/
theorem isTorusIsotropic_scalarPiSubgroup {Γ₁ Γ₂ : Subgroup U}
    (h₁ : ∀ x ∈ Γ₁, ∀ y ∈ Γ₁, H x y = 1)
    (h₂₁ : ∀ δ ∈ Γ₂, ∀ x ∈ Γ₁, H δ x ^ ((r : ℤ) - 1 + 2 * r * c) = 1)
    (h₂₂ : ∀ δ ∈ Γ₂, ∀ x ∈ Γ₂, H δ x ^ ((r : ℤ) * ((r : ℤ) - 1 + 2 * r * c)) = 1) :
    IsTorusIsotropic H c (scalarPiSubgroup (r := r) Γ₁ Γ₂) := by
  have hdet : ∀ s : Fin r → U, (∀ j, s j ∈ Γ₁) → diagonalDeterminant s ∈ Γ₁ := fun s hs => by
    rw [diagonalDeterminant_apply]
    exact Γ₁.prod_mem fun j _ => hs j
  have hdec : ∀ (g : Fin r → U) (δ : U), g = (fun _ => δ) * fun j => g j / δ :=
    fun g δ => funext fun j => (mul_div_cancel δ (g j)).symm
  rintro g ⟨δ, hδ, hg⟩ g' ⟨δ', hδ', hg'⟩
  have e1 : torusCommutatorPairing H c (fun _ => δ : Fin r → U) (fun _ => δ') = 1 := by
    rw [torusCommutatorPairing_const_right H hskew, diagonalDeterminant_const,
      show H (δ ^ r) δ' = H δ δ' ^ r from map_pow (H.flip δ') δ r, ← zpow_natCast, ← zpow_mul]
    exact h₂₂ δ hδ δ' hδ'
  have e2 : torusCommutatorPairing H c (fun _ => δ) (fun j => g' j / δ') = 1 := by
    rw [torusCommutatorPairing_const_left H hskew]
    exact h₂₁ δ hδ _ (hdet _ hg')
  have e3 : torusCommutatorPairing H c (fun j => g j / δ) (fun _ => δ') = 1 := by
    rw [torusCommutatorPairing_const_right H hskew, hskew δ', inv_zpow,
      h₂₁ δ' hδ' _ (hdet _ hg), inv_one]
  have e4 : torusCommutatorPairing H c (fun j => g j / δ) (fun j => g' j / δ') = 1 :=
    torusCommutatorPairing_eq_one_of_forall_mem H hskew c h₁ hg hg'
  rw [hdec g δ, hdec g' δ']
  simp only [map_mul, MonoidHom.mul_apply, e1, e2, e3, e4, mul_one]

/-- Kazhdan–Patterson, Proposition 0.3.1, the converse half of the proof: under the hypotheses
of the proposition, a tuple whose commutator pairing with every element of
`scalarPiSubgroup Γ₁ Γ₂` is trivial lies in `scalarPiSubgroup Γ₁ Γ₂`. -/
theorem mem_scalarPiSubgroup_of_forall {Γ₁ Γ₂ : Subgroup U}
    (h₁ : ∀ γ, γ ∈ Γ₁ ↔ ∀ x ∈ Γ₁, H γ x = 1)
    (h₂ : ∀ γ, γ ∈ Γ₂ ↔ (∀ x ∈ Γ₁, H γ x ^ ((r : ℤ) - 1 + 2 * r * c) = 1) ∧
      ∀ x ∈ Γ₂, H γ x ^ ((r : ℤ) * ((r : ℤ) - 1 + 2 * r * c)) = 1)
    {g : Fin r → U}
    (hg : ∀ h ∈ scalarPiSubgroup (r := r) Γ₁ Γ₂, torusCommutatorPairing H c g h = 1) :
    g ∈ scalarPiSubgroup Γ₁ Γ₂ := by
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = diagonalDeterminant g ^ (2 * c + 1) := ⟨_, rfl⟩
  -- Testing against `(1, …, t, …, 1)` with `t ∈ Γ₁` gives `g_j / Δ ∈ Γ₁`.
  have hτ : ∀ j, g j / Δ ∈ Γ₁ := by
    intro j
    have h' : Δ / g j ∈ Γ₁ := (h₁ _).mpr fun x hx => by
      have hmem : (Pi.mulSingle j x : Fin r → U) ∈ scalarPiSubgroup Γ₁ Γ₂ :=
        pi_mem_scalarPiSubgroup fun i => by
          by_cases hij : i = j
          · subst hij
            rw [Pi.mulSingle_eq_same]
            exact hx
          · rw [Pi.mulSingle_eq_of_ne hij]
            exact Γ₁.one_mem
      have := hg _ hmem
      rwa [torusCommutatorPairing_mulSingle H hskew, ← hΔ] at this
    rw [← inv_div]
    exact Γ₁.inv_mem h'
  -- Write `det g = P Δ^r` with `P = ∏ (g_j / Δ) ∈ Γ₁`.
  obtain ⟨P, hPdef⟩ : ∃ P, P = ∏ j, g j / Δ := ⟨_, rfl⟩
  have hP : P ∈ Γ₁ := hPdef ▸ Γ₁.prod_mem fun j _ => hτ j
  have hdet : diagonalDeterminant g = P * Δ ^ r := by
    rw [diagonalDeterminant_apply, hPdef, ← Fin.prod_const r Δ, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (div_mul_cancel (g j) Δ).symm
  -- Hence `Δ^{r-1+2rc} = (P^{2c+1})⁻¹ ∈ Γ₁`.
  have hΔm : Δ ^ ((r : ℤ) - 1 + 2 * r * c) = (P ^ (2 * c + 1))⁻¹ := by
    have h1 : Δ = P ^ (2 * c + 1) * Δ ^ ((r : ℤ) * (2 * c + 1)) := by
      conv_lhs => rw [hΔ, hdet]
      rw [mul_zpow, ← zpow_natCast Δ r, ← zpow_mul]
    have h2 : Δ ^ ((r : ℤ) - 1 + 2 * r * c) = Δ ^ ((r : ℤ) * (2 * c + 1)) * Δ⁻¹ := by
      rw [← zpow_neg_one, ← zpow_add]
      congr 1
      ring
    apply eq_inv_of_mul_eq_one_left
    rw [h2, mul_right_comm, mul_comm (Δ ^ _) (P ^ _), ← h1, mul_inv_cancel]
  have hΔ₁ : ∀ x ∈ Γ₁, H Δ x ^ ((r : ℤ) - 1 + 2 * r * c) = 1 := fun x hx => by
    rw [show H Δ x ^ ((r : ℤ) - 1 + 2 * r * c) = H (Δ ^ ((r : ℤ) - 1 + 2 * r * c)) x from
      (map_zpow (H.flip x) Δ _).symm, hΔm]
    exact (h₁ _).mp (Γ₁.inv_mem (Γ₁.zpow_mem hP _)) x hx
  -- Testing against `(δ, …, δ)` with `δ ∈ Γ₂` gives `H(Δ, δ)^{r(r-1+2rc)} = 1`.
  have hΔ₂ : ∀ δ ∈ Γ₂, H Δ δ ^ ((r : ℤ) * ((r : ℤ) - 1 + 2 * r * c)) = 1 := fun δ hδ => by
    have := hg _ (const_mem_scalarPiSubgroup hδ)
    rw [torusCommutatorPairing_const_right H hskew, hdet,
      show H (P * Δ ^ r) δ = H P δ * H Δ δ ^ r by
        rw [show H (P * Δ ^ r) δ = (H.flip δ) (P * Δ ^ r) from rfl, map_mul, map_pow]
        rfl,
      mul_zpow, hskew δ P, inv_zpow, ((h₂ δ).mp hδ).1 P hP, inv_one, one_mul,
      ← zpow_natCast, ← zpow_mul] at this
    exact this
  exact ⟨Δ, (h₂ Δ).mpr ⟨hΔ₁, hΔ₂⟩, hτ⟩

/-- Kazhdan–Patterson, Proposition 0.3.1, in the form proved there: under the hypotheses of the
proposition, a tuple lies in `scalarPiSubgroup Γ₁ Γ₂` if and only if its commutator pairing
with every element of `scalarPiSubgroup Γ₁ Γ₂` is trivial. -/
theorem mem_scalarPiSubgroup_iff_forall {Γ₁ Γ₂ : Subgroup U}
    (h₁ : ∀ γ, γ ∈ Γ₁ ↔ ∀ x ∈ Γ₁, H γ x = 1)
    (h₂ : ∀ γ, γ ∈ Γ₂ ↔ (∀ x ∈ Γ₁, H γ x ^ ((r : ℤ) - 1 + 2 * r * c) = 1) ∧
      ∀ x ∈ Γ₂, H γ x ^ ((r : ℤ) * ((r : ℤ) - 1 + 2 * r * c)) = 1)
    (g : Fin r → U) :
    g ∈ scalarPiSubgroup Γ₁ Γ₂ ↔
      ∀ h ∈ scalarPiSubgroup (r := r) Γ₁ Γ₂, torusCommutatorPairing H c g h = 1 := by
  refine ⟨fun hg h hh => ?_, mem_scalarPiSubgroup_of_forall H hskew c h₁ h₂⟩
  refine isTorusIsotropic_scalarPiSubgroup H hskew c (fun x hx => (h₁ x).mp hx)
    (fun δ hδ => ((h₂ δ).mp hδ).1) (fun δ hδ => ((h₂ δ).mp hδ).2) g hg h hh

/-- **Kazhdan–Patterson, Proposition 0.3.1.** Let `H` be a skew-symmetric pairing on `U` and
`Γ₁`, `Γ₂` subgroups of `U` with `Γ₁ = {γ : H(γ, Γ₁) = 1}` and
`Γ₂ = {γ : H(γ, Γ₁)^{r-1+2rc} = 1} ∩ {γ : H(γ, Γ₂)^{r(r-1+2rc)} = 1}`. Then the subgroup of
tuples `(δ t_j)_j` with `δ ∈ Γ₂` and `t_j ∈ Γ₁` is a maximal isotropic subgroup of `U^r` for
the commutator pairing `torusCommutatorPairing H c`. -/
theorem maximal_isTorusIsotropic_scalarPiSubgroup {Γ₁ Γ₂ : Subgroup U}
    (h₁ : ∀ γ, γ ∈ Γ₁ ↔ ∀ x ∈ Γ₁, H γ x = 1)
    (h₂ : ∀ γ, γ ∈ Γ₂ ↔ (∀ x ∈ Γ₁, H γ x ^ ((r : ℤ) - 1 + 2 * r * c) = 1) ∧
      ∀ x ∈ Γ₂, H γ x ^ ((r : ℤ) * ((r : ℤ) - 1 + 2 * r * c)) = 1) :
    Maximal (IsTorusIsotropic H c) (scalarPiSubgroup (r := r) Γ₁ Γ₂) := by
  refine ⟨isTorusIsotropic_scalarPiSubgroup H hskew c (fun x hx => (h₁ x).mp hx)
    (fun δ hδ => ((h₂ δ).mp hδ).1) (fun δ hδ => ((h₂ δ).mp hδ).2), fun T hT hle g hg => ?_⟩
  exact mem_scalarPiSubgroup_of_forall H hskew c h₁ h₂ fun h hh => hT g hg h (hle hh)

end Commutator

end Langlands.KazhdanPatterson
