import Langlands.Covering.KazhdanPatterson.KPRootPowerWeyl
import Langlands.Covering.KazhdanPatterson.KPWeylStabilizer

/-! # Root characters of Weyl twists of torus central characters -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap)

attribute [local instance] trivialCoefficientAction

section DiagonalPower

variable {F A : Type*} [Field F] [CommGroup A] {r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) A)
  (H : Fˣ →* Fˣ →* A) (c : ℤ) (n : ℕ) (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

/-- Twisting by the composite of two Weyl lifts is the composite of the two twists. -/
theorem kpWeylTwist_kpWeylTwist {w₁ w₂ : Equiv.Perm (Fin r)} {g₁ g₂ : σ.Extension}
    (h₁ : projection σ g₁ = GeneralLinear.permutation r F w₁)
    (h₂ : projection σ g₂ = GeneralLinear.permutation r F w₂)
    (h₁₂ : projection σ (g₁ * g₂) = GeneralLinear.permutation r F (w₁ * w₂))
    (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ) :
    kpWeylTwist σ h₁ (kpWeylTwist σ h₂ ω) = kpWeylTwist σ h₁₂ ω := by
  refine MonoidHom.ext fun z => ?_
  rw [kpWeylTwist_apply, kpWeylTwist_apply, kpWeylTwist_apply]
  apply congrArg ω
  apply Subtype.ext (Subtype.ext ?_)
  change g₂⁻¹ * (g₁⁻¹ * ((z : leviPreimage (singletons r) σ) : σ.Extension) * g₁) * g₂ =
    (g₁ * g₂)⁻¹ * ((z : leviPreimage (singletons r) σ) : σ.Extension) * (g₁ * g₂)
  group

include hσ in
private theorem pow_left_of_right_eq_diagonal (y : σ.Extension) (t : Fin r → Fˣ)
    (hy : y.right = diagonalUnits t) (k : ℕ) :
    (y ^ k).left = y.left ^ k * ∏ l ∈ Finset.range k, torusPairing H c t t ^ l := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hr : (y ^ k).right = diagonalUnits (t ^ k) := by
      change projection σ (y ^ k) = _
      rw [map_pow, show projection σ y = _ from hy, ← map_pow]
    rw [pow_succ y, NormalizedTwoCocycle.Extension.mul_left, ih, hr, hy, hσ,
      map_pow (torusPairing H c) t k, MonoidHom.pow_apply, Finset.prod_range_succ, pow_succ]
    change _ * y.left * _ = _
    ac_rfl

include hσ hA in
/-- The `n`-th power of an element over the diagonal matrix of `t` is the section at the
diagonal matrix of `t ^ n`, times a coefficient depending only on the torus pairing of `t`
with itself. -/
private theorem pow_eq_inl_mul_sectionMap (y : σ.Extension) (t : Fin r → Fˣ)
    (hy : y.right = diagonalUnits t) :
    y ^ n = inl σ (∏ l ∈ Finset.range n, torusPairing H c t t ^ l) *
      sectionMap σ (diagonalUnits (t ^ n)) := by
  rw [← NormalizedTwoCocycle.Extension.inl_mul_sectionMap σ (y ^ n),
    pow_left_of_right_eq_diagonal σ H c hσ y t hy n, hA, one_mul]
  congr 2
  change projection σ (y ^ n) = _
  rw [map_pow, show projection σ y = _ from hy, ← map_pow]

include hσ hA in
/-- Conjugation by a lift of a permutation matrix moves the section at an `n`-th power of a
diagonal matrix to the section at the permuted `n`-th power, when the torus pairing of the
tuple with itself is unchanged by the permutation. -/
theorem inv_mul_sectionMap_diagonal_pow_mul {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w) (t : Fin r → Fˣ)
    (ht : torusPairing H c (fun i => t (w i)) (fun i => t (w i)) = torusPairing H c t t) :
    g⁻¹ * sectionMap σ (diagonalUnits (t ^ n)) * g =
      sectionMap σ (diagonalUnits ((fun i => t (w i)) ^ n)) := by
  let y := sectionMap σ (diagonalUnits t)
  let κ := ∏ l ∈ Finset.range n, torusPairing H c t t ^ l
  have hy : y ^ n = inl σ κ * sectionMap σ (diagonalUnits (t ^ n)) :=
    pow_eq_inl_mul_sectionMap σ H c n hA hσ y t rfl
  have hz : (g⁻¹ * y * g).right = diagonalUnits (fun i => t (w i)) := by
    change projection σ (g⁻¹ * y * g) = _
    rw [map_mul, map_mul, map_inv, hg]
    exact permutation_inv_mul_diagonalUnits_mul w t
  have hz' := pow_eq_inl_mul_sectionMap σ H c n hA hσ (g⁻¹ * y * g) _ hz
  have hp (k : ℕ) : (g⁻¹ * y * g) ^ k = g⁻¹ * y ^ k * g := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, pow_succ]; group
  rw [ht, hp, hy] at hz'
  have hκ : g⁻¹ * (inl σ κ * sectionMap σ (diagonalUnits (t ^ n))) * g =
      inl σ κ * (g⁻¹ * sectionMap σ (diagonalUnits (t ^ n)) * g) := by
    have hc := NormalizedTwoCocycle.Extension.conjugate_inl σ g⁻¹ κ
    rw [inv_inv] at hc
    calc g⁻¹ * (inl σ κ * sectionMap σ (diagonalUnits (t ^ n))) * g
        = (g⁻¹ * inl σ κ * g) * (g⁻¹ * sectionMap σ (diagonalUnits (t ^ n)) * g) := by group
      _ = _ := by rw [hc]; rfl
  rw [hκ] at hz'
  exact mul_left_cancel hz'

end DiagonalPower

section RootDiagonal

variable {F A : Type*} [Field F] [CommGroup A] {r : ℕ}

theorem kpRootDiagonal_apply_eq (i j : Fin r) (x : Fˣ) (k : Fin r) :
    kpRootDiagonal i j x k =
      (Pi.mulSingle i x : Fin r → Fˣ) k * ((Pi.mulSingle j x : Fin r → Fˣ) k)⁻¹ :=
  rfl

/-- Composing a root diagonal tuple with a permutation gives the root diagonal tuple of the
permuted root. -/
theorem kpRootDiagonal_comp_perm (i j : Fin r) (w : Equiv.Perm (Fin r)) (x : Fˣ) :
    (fun k => kpRootDiagonal i j x (w k)) = kpRootDiagonal (w⁻¹ i) (w⁻¹ j) x := by
  funext k
  simp only [kpRootDiagonal_apply_eq, Pi.mulSingle_apply, Equiv.Perm.eq_inv_iff_eq]

/-- The root diagonal tuple for the reversed root is the inverse tuple. -/
theorem kpRootDiagonal_swap (i j : Fin r) :
    kpRootDiagonal (F := F) j i = (kpRootDiagonal i j)⁻¹ := by
  refine MonoidHom.ext fun x => funext fun k => ?_
  simp only [MonoidHom.inv_apply, Pi.inv_apply, kpRootDiagonal_apply_eq, mul_inv_rev, inv_inv]

/-- The torus pairing of two root diagonal tuples for the same root is the inverse of the symbol
of the two parameters, for either order of the two positions. -/
theorem torusPairing_kpRootDiagonal (H : Fˣ →* Fˣ →* A) (c : ℤ) {i j : Fin r}
    (hij : i ≠ j) (x y : Fˣ) :
    torusPairing H c (kpRootDiagonal i j x) (kpRootDiagonal i j y) = (H x y)⁻¹ := by
  classical
  have hdet (z : Fˣ) : ∏ k, kpRootDiagonal i j z k = 1 := by
    simp only [kpRootDiagonal_apply_eq, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
      Finset.prod_pi_mulSingle', Finset.mem_univ, ite_true, mul_inv_cancel]
  have hti (z : Fˣ) : kpRootDiagonal i j z i = z := by simp [kpRootDiagonal_apply hij]
  have htj (z : Fˣ) : kpRootDiagonal i j z j = z⁻¹ := by
    simp [kpRootDiagonal_apply hij, hij.symm]
  have hto (z : Fˣ) (k : Fin r) (hki : k ≠ i) (hkj : k ≠ j) : kpRootDiagonal i j z k = 1 := by
    simp [kpRootDiagonal_apply hij, hki, hkj]
  let p : Fin r × Fin r := if i < j then (i, j) else (j, i)
  have hp : p.1 < p.2 := by
    by_cases h : i < j
    · simp only [p, h, ite_true]
    · simpa only [p, h, ite_false] using lt_of_le_of_ne (not_lt.mp h) hij.symm
  have hpval : H (kpRootDiagonal i j x p.1) (kpRootDiagonal i j y p.2) = (H x y)⁻¹ := by
    by_cases h : i < j
    · simp only [p, h, ite_true, hti, htj, map_inv]
    · simp only [p, h, ite_false, hti, htj, map_inv, MonoidHom.inv_apply]
  rw [torusPairing_apply, hdet, hdet, map_one, one_zpow, mul_one]
  rw [Finset.prod_eq_single_of_mem p (by simpa using hp)]
  · exact hpval
  · intro q hq hqp
    have hq' : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    by_cases h1 : q.1 = i ∨ q.1 = j
    · by_cases h2 : q.2 = i ∨ q.2 = j
      · exfalso
        apply hqp
        have hne : q.1 ≠ q.2 := hq'.ne
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hne
        · have hlt : i < j := h1 ▸ h2 ▸ hq'
          simp only [p, hlt, ite_true]
          exact Prod.ext h1 h2
        · have hlt : ¬ i < j := fun h => absurd (h1 ▸ h2 ▸ hq') (not_lt.mpr h.le)
          simp only [p, hlt, ite_false]
          exact Prod.ext h1 h2
        · exact absurd (h1.trans h2.symm) hne
      · push Not at h2
        rw [hto y q.2 h2.1 h2.2, map_one]
    · push Not at h1
      rw [hto x q.1 h1.1 h1.2, map_one, MonoidHom.one_apply]

/-- The torus pairing of a root diagonal tuple with itself is the inverse of the symbol of `x`
with itself, for either order of the two positions. -/
theorem torusPairing_kpRootDiagonal_self (H : Fˣ →* Fˣ →* A) (c : ℤ) {i j : Fin r}
    (hij : i ≠ j) (x : Fˣ) :
    torusPairing H c (kpRootDiagonal i j x) (kpRootDiagonal i j x) = (H x x)⁻¹ :=
  torusPairing_kpRootDiagonal H c hij x x

end RootDiagonal

section LocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

/-- Every root character of `ω`, at both orders of each pair of distinct positions, differs from
the residue-normalized absolute value and from its inverse. -/
def IsKPRootNonresonant (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ) : Prop :=
  ∀ i j : Fin r, i ≠ j →
    kpRootPowerCharacter σ H c n hA hσ ω i j ≠ kpAbsoluteValueCharacter F ∧
      kpRootPowerCharacter σ H c n hA hσ ω i j ≠ (kpAbsoluteValueCharacter F)⁻¹

/-- It suffices to check the positive roots. -/
theorem isKPRootNonresonant_iff (ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ) :
    IsKPRootNonresonant σ H c hA hσ ω ↔
      ∀ i j : Fin r, i < j →
        kpRootPowerCharacter σ H c n hA hσ ω i j ≠ kpAbsoluteValueCharacter F ∧
          kpRootPowerCharacter σ H c n hA hσ ω i j ≠ (kpAbsoluteValueCharacter F)⁻¹ := by
  refine ⟨fun h i j hij => h i j hij.ne, fun h i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h i j hlt
  · obtain ⟨h1, h2⟩ := h j i hgt
    rw [kpRootPowerCharacter_swap]
    refine ⟨fun he => h2 (MonoidHom.ext fun x => ?_), fun he => h1 (MonoidHom.ext fun x => ?_)⟩
    · have hx := DFunLike.congr_fun he x
      rw [MonoidHom.inv_apply] at hx
      rw [MonoidHom.inv_apply, ← hx, inv_inv]
    · have hx := DFunLike.congr_fun he x
      rw [MonoidHom.inv_apply, MonoidHom.inv_apply] at hx
      exact inv_injective hx

/-- Non-resonance is preserved by every Weyl twist. -/
theorem IsKPRootNonresonant.kpWeylTwist
    {ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ}
    (hω : IsKPRootNonresonant σ H c hA hσ ω) {g : σ.Extension} {w : Equiv.Perm (Fin r)}
    (hg : projection σ g = GeneralLinear.permutation r F w) :
    IsKPRootNonresonant σ H c hA hσ (kpWeylTwist σ hg ω) := by
  intro i j hij
  rw [kpRootPowerCharacter_weylTwist]
  exact hω _ _ fun h => hij (w.symm.injective h)

end LocalField

end Langlands.KazhdanPatterson
