import Langlands.Endoscopy.Data.OutFixedTorus
import Langlands.Endoscopy.Data.OutPositive
import Langlands.Endoscopy.Data.OutTorusLattice

/-! # Centralizing elements of a twisted centralizer: the matrix core -/

noncomputable section
set_option autoImplicit false

open Matrix NormedSpace Langlands.LinearLieGroup
open Langlands.GroupScheme.GeneralLinear Langlands.Group.AlgebraicMatrixPowers
  Langlands.Group.AlgebraicPolar Langlands.Group.FormSelfAdjointMean
open scoped ComplexOrder

namespace Langlands.Endoscopy.Data.OutKernel

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}

local notation "𝕄" => Matrix (Fin n) (Fin n) ℂ

/-- The real subspace of matrices commuting with every element of `G`. -/
def commutant (G : Subgroup (GL (Fin n) ℂ)) : Submodule ℝ 𝕄 where
  carrier := {Y | ∀ g ∈ G, Commute (g : 𝕄) Y}
  add_mem' hX hY g hg := (hX g hg).add_right (hY g hg)
  zero_mem' _ _ := Commute.zero_right _
  smul_mem' r _ hX g hg := (hX g hg).smul_right r

theorem mem_commutant {G : Subgroup (GL (Fin n) ℂ)} {Y : 𝕄} :
    Y ∈ commutant G ↔ ∀ g ∈ G, Commute (g : 𝕄) Y := Iff.rfl

/-- Conjugation by a power of an element normalizing `G` normalizes `G`. -/
theorem pow_conj_mem {G : Subgroup (GL (Fin n) ℂ)} {d : GL (Fin n) ℂ}
    (hdG : ∀ g ∈ G, d * g * d⁻¹ ∈ G) (k : ℕ) {g : GL (Fin n) ℂ} (hg : g ∈ G) :
    d ^ k * g * (d ^ k)⁻¹ ∈ G := by
  induction k with
  | zero => simpa using hg
  | succ k ih =>
    have := hdG _ ih
    rw [pow_succ', _root_.mul_inv_rev]
    simpa only [mul_assoc] using this

/-- Conjugation by the inverse of a finite-order element normalizing `G` normalizes `G`. -/
theorem inv_conj_mem {G : Subgroup (GL (Fin n) ℂ)} {d : GL (Fin n) ℂ}
    (hdG : ∀ g ∈ G, d * g * d⁻¹ ∈ G) {m : ℕ} (hm : 0 < m) (hdm : d ^ m = 1)
    {g : GL (Fin n) ℂ} (hg : g ∈ G) : d⁻¹ * g * d ∈ G := by
  have h := pow_conj_mem hdG (m - 1) hg
  have e : d ^ (m - 1) = d⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [pow_sub_one_mul hm.ne', hdm])
  rwa [e, inv_inv] at h

/-- Conjugation by a finite-order element normalizing `G` preserves the commutant of `G`. -/
theorem conjLin_mem_commutant {G : Subgroup (GL (Fin n) ℂ)} {d : GL (Fin n) ℂ}
    (hdG : ∀ g ∈ G, d * g * d⁻¹ ∈ G) {m : ℕ} (hm : 0 < m) (hdm : d ^ m = 1) {Y : 𝕄}
    (hY : Y ∈ commutant G) : conjLin d Y ∈ commutant G := by
  intro g hg
  have h := conjLin_commute d (hY _ (inv_conj_mem hdG hm hdm hg))
  have e : conjLin d ((d⁻¹ * g * d : GL (Fin n) ℂ) : 𝕄) = (g : 𝕄) := by
    rw [conjLin_apply, ← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  rwa [e] at h

/-- The star of an exponential. -/
theorem star_expUnit (X : 𝕄) : star (expUnit 𝕄 X) = expUnit 𝕄 Xᴴ := by
  apply Units.ext
  rw [Units.coe_star, coe_expUnit, coe_expUnit, star_eq_conjTranspose]
  exact (Matrix.exp_conjTranspose X).symm

/-- The Lie algebra of a star-stable closed subgroup is stable under conjugate transpose. -/
theorem conjTranspose_mem_lieSubmodule {G : Subgroup (GL (Fin n) ℂ)}
    (hG : IsClosed (G : Set (GL (Fin n) ℂ))) (hGs : ∀ g ∈ G, star g ∈ G) {X : 𝕄}
    (hX : X ∈ lieSubmodule G hG) : Xᴴ ∈ lieSubmodule G hG := by
  show ∀ t : ℝ, expUnit 𝕄 (t • Xᴴ) ∈ G
  intro t
  have := hGs _ (hX t)
  rwa [star_expUnit, conjTranspose_smul, star_trivial] at this

/-- An element of `GL` commuting with every element of a closed subgroup commutes with its Lie
algebra. -/
theorem commute_of_mem_lieSubmodule {G : Subgroup (GL (Fin n) ℂ)}
    (hG : IsClosed (G : Set (GL (Fin n) ℂ))) {a : 𝕄} (ha : ∀ g ∈ G, Commute (g : 𝕄) a) {X : 𝕄}
    (hX : X ∈ lieSubmodule G hG) : Commute a X :=
  commute_of_forall_commute_expUnit_smul fun t => (ha _ (hX t)).symm

/-- For unitary `d`, `star d = d⁻¹`. -/
theorem star_eq_inv_of_mem_unitaryUnits {d : GL (Fin n) ℂ} (hd : d ∈ unitaryUnits n) :
    star d = d⁻¹ :=
  Units.ext (by rw [Units.coe_star, coe_inv_of_mem_unitaryUnits hd, star_eq_conjTranspose])

/-- Conjugation by a unitary matrix commutes with the conjugate transpose. -/
theorem conjLin_conjTranspose {d : GL (Fin n) ℂ} (hd : d ∈ unitaryUnits n) (X : 𝕄) :
    conjLin d Xᴴ = (conjLin d X)ᴴ := by
  rw [conjLin_apply, conjLin_apply, coe_inv_of_mem_unitaryUnits hd, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]

/-- The conjugate of a Hermitian matrix by a unitary matrix is Hermitian. -/
theorem conjLin_isHermitian {d : GL (Fin n) ℂ} (hd : d ∈ unitaryUnits n) {X : 𝕄}
    (hX : X.IsHermitian) : (conjLin d X).IsHermitian := by
  rw [IsHermitian, ← conjLin_conjTranspose hd, hX.eq]

/-- The average `(1/m) ∑_{j<m} d^j X d^{-j}` of the conjugates of `X` by the powers of `d`. -/
def average (d : GL (Fin n) ℂ) (m : ℕ) (X : 𝕄) : 𝕄 :=
  (1 / (m : ℝ)) • ∑ j ∈ Finset.range m, conjLin (d ^ j) X

/-- For `d ^ m = 1`, the average of the conjugates of `X` is fixed by conjugation by `d`. -/
theorem conjLin_average {d : GL (Fin n) ℂ} {m : ℕ} (hdm : d ^ m = 1) (X : 𝕄) :
    conjLin d (average d m X) = average d m X := by
  unfold average
  rw [map_smul, map_sum]
  congr 1
  simp_rw [← conjLin_mul_left, ← pow_succ']
  have key := (Finset.sum_range_succ' (fun j => conjLin (d ^ j) X) m).symm.trans
    (Finset.sum_range_succ (fun j => conjLin (d ^ j) X) m)
  simp only [hdm, pow_zero] at key
  exact add_right_cancel key

theorem average_mem {G : Subgroup (GL (Fin n) ℂ)} (hG : IsClosed (G : Set (GL (Fin n) ℂ)))
    {d : GL (Fin n) ℂ} (hdG : ∀ g ∈ G, d * g * d⁻¹ ∈ G) {m : ℕ} {X : 𝕄}
    (hX : X ∈ lieSubmodule G hG) : average d m X ∈ lieSubmodule G hG :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
    conjLin_mem_lieSubmodule hG (fun _ hk => pow_conj_mem hdG j hk) hX)

/-- If `d X d⁻¹ - X` commutes with `G`, so does `d^j X d^{-j} - X`. -/
theorem conjLin_pow_sub_mem_commutant {G : Subgroup (GL (Fin n) ℂ)} {d : GL (Fin n) ℂ}
    (hdG : ∀ g ∈ G, d * g * d⁻¹ ∈ G) {m : ℕ} (hm : 0 < m) (hdm : d ^ m = 1) {X : 𝕄}
    (hW : conjLin d X - X ∈ commutant G) (j : ℕ) : conjLin (d ^ j) X - X ∈ commutant G := by
  induction j with
  | zero => rw [pow_zero, conjLin_one, sub_self]; exact Submodule.zero_mem _
  | succ j ih =>
    have e : conjLin (d ^ (j + 1)) X - X =
        conjLin d (conjLin (d ^ j) X - X) + (conjLin d X - X) := by
      rw [pow_succ', conjLin_mul_left, map_sub]; abel
    rw [e]
    exact Submodule.add_mem _ (conjLin_mem_commutant hdG hm hdm ih) hW

/-- If `d X d⁻¹ - X` commutes with `G`, so does the difference between the average of the
conjugates of `X` and `X`. -/
theorem average_sub_mem_commutant {G : Subgroup (GL (Fin n) ℂ)} {d : GL (Fin n) ℂ}
    (hdG : ∀ g ∈ G, d * g * d⁻¹ ∈ G) {m : ℕ} (hm : 0 < m) (hdm : d ^ m = 1) {X : 𝕄}
    (hW : conjLin d X - X ∈ commutant G) : average d m X - X ∈ commutant G := by
  have e : average d m X - X =
      (1 / (m : ℝ)) • ∑ j ∈ Finset.range m, (conjLin (d ^ j) X - X) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub, average,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div_mul_cancel (Nat.cast_ne_zero.mpr hm.ne'),
      one_smul]
  rw [e]
  exact Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun j _ => conjLin_pow_sub_mem_commutant hdG hm hdm hW j)

/-- **The positive part of a twisted-centralizing element.** Let `G` be a closed, star-stable,
polynomially defined matrix group, `d` a unitary matrix of finite order normalizing `G`, and
`c ∈ G` an element commuting with the `d`-fixed part of the Lie algebra of `G` whose commutator
`c d c⁻¹ d⁻¹` is central in `G`. Then `c = u exp(X₁) exp(Z)` with `X₁` in the `d`-fixed Lie
algebra, `Z` in the Lie algebra and commuting with `G`, and `u ∈ G` unitary, commuting with the
`d`-fixed Lie algebra, with `d u d⁻¹ u⁻¹` central in `G`. -/
theorem exists_unitary_factor
    {G : Subgroup (GL (Fin n) ℂ)} (hGP : IsPolynomiallyDefined G)
    (hGc : IsClosed (G : Set (GL (Fin n) ℂ))) (hGs : ∀ g ∈ G, star g ∈ G)
    {d : GL (Fin n) ℂ} (hd : d ∈ unitaryUnits n) {m : ℕ} (hm : 0 < m) (hdm : d ^ m = 1)
    (hdG : ∀ g ∈ G, d * g * d⁻¹ ∈ G) {c : GL (Fin n) ℂ} (hc : c ∈ G)
    (hcθ : ∀ X ∈ lieSubmodule G hGc, conjLin d X = X → Commute (c : 𝕄) X)
    (hz : c * d * c⁻¹ * d⁻¹ ∈ G) (hzc : ∀ g ∈ G, Commute (c * d * c⁻¹ * d⁻¹) g) :
    ∃ X₁ ∈ lieSubmodule G hGc, conjLin d X₁ = X₁ ∧
      ∃ Z ∈ lieSubmodule G hGc, Z ∈ commutant G ∧
      ∃ u ∈ G ⊓ unitaryUnits n, c = u * expUnit 𝕄 X₁ * expUnit 𝕄 Z ∧
        (∀ X ∈ lieSubmodule G hGc, conjLin d X = X → Commute (u : 𝕄) X) ∧
        ∀ g ∈ G, Commute (d * u * d⁻¹ * u⁻¹) g := by
  set z := c * d * c⁻¹ * d⁻¹ with hzdef
  have hdstar : star d = d⁻¹ := star_eq_inv_of_mem_unitaryUnits hd
  have hθc : d * c * d⁻¹ = z⁻¹ * c := by rw [hzdef]; group
  have hzi : ∀ g ∈ G, Commute z⁻¹ g := fun g hg => (hzc g hg).inv_left
  have hstar_central : ∀ a : GL (Fin n) ℂ, (∀ g ∈ G, Commute a g) →
      ∀ g ∈ G, Commute (star a) g := by
    intro a ha g hg
    have := (ha _ (hGs g hg)).star_star
    rwa [star_star] at this
  -- the positive part `P = c* c` and its twist `θ(P) = v P`
  set P := star c * c with hPdef
  have hP : P.val.PosDef := posDef_star_mul_self c
  have hPG : P ∈ G := G.mul_mem (hGs c hc) hc
  set v := star z⁻¹ * z⁻¹ with hvdef
  have hv : v.val.PosDef := posDef_star_mul_self _
  have hvG : v ∈ G := G.mul_mem (hGs _ (G.inv_mem hz)) (G.inv_mem hz)
  have hvc : ∀ g ∈ G, Commute v g := fun g hg =>
    (hstar_central _ hzi g hg).mul_left (hzi g hg)
  have hθP : d * P * d⁻¹ = v * P := by
    have h1 : d * P * d⁻¹ = star (d * c * d⁻¹) * (d * c * d⁻¹) := by
      rw [star_mul, star_mul, star_inv, hdstar, inv_inv, hPdef]; group
    have h2 : Commute (star z⁻¹ * z⁻¹) (star c) := hvc _ (hGs c hc)
    rw [h1, hθc, star_mul, hvdef, hPdef]
    calc star c * star z⁻¹ * (z⁻¹ * c) = star c * (star z⁻¹ * z⁻¹) * c := by
          simp only [mul_assoc]
      _ = star z⁻¹ * z⁻¹ * star c * c := by rw [h2.eq]
      _ = star z⁻¹ * z⁻¹ * (star c * c) := by simp only [mul_assoc]
  -- logarithms
  set XP := posLog P hP with hXPdef
  set Xv := posLog v hv with hXvdef
  have hXPmem : XP ∈ lieSubmodule G hGc := posLog_mem_lieSubmodule hGP hGc hP hPG
  have hXvmem : Xv ∈ lieSubmodule G hGc := posLog_mem_lieSubmodule hGP hGc hv hvG
  have hXvc : Xv ∈ commutant G := fun g hg => commute_posLog hv (hvc g hg).symm
  have hXPXv : Commute XP Xv := by
    refine (commute_of_forall_commute_expUnit_smul fun t => ?_).symm
    rw [hXPdef, expUnit_smul_posLog]
    exact (hXvc _ (positivePower_mem G hGP P hP hPG t)).symm
  have hθXP : conjLin d XP = XP + Xv := by
    apply eq_of_exp_eq (conjLin_isHermitian hd (posLog_isHermitian P hP))
      ((posLog_isHermitian P hP).add (posLog_isHermitian v hv))
    have h : expUnit 𝕄 (conjLin d XP) = expUnit 𝕄 (XP + Xv) := by
      rw [expUnit_conjLin, expUnit_add_of_commute hXPXv, hXPdef, hXvdef, expUnit_posLog,
        expUnit_posLog, hθP]
      exact (hvc P hPG).eq
    have h' := congrArg Units.val h
    rwa [coe_expUnit, coe_expUnit] at h'
  -- halves: `q = exp X = P^{1/2}` and `θ X = X + W`
  set X : 𝕄 := (1 / 2 : ℝ) • XP with hXdef
  set W : 𝕄 := (1 / 2 : ℝ) • Xv with hWdef
  have hθX : conjLin d X - X = W := by
    rw [hXdef, hWdef, map_smul, hθXP, smul_add]; abel
  have hWc : W ∈ commutant G := Submodule.smul_mem _ _ hXvc
  have hXmem : X ∈ lieSubmodule G hGc := Submodule.smul_mem _ _ hXPmem
  have hXW : Commute X W := (hXPXv.smul_left _).smul_right _
  set q := expUnit 𝕄 X with hqdef
  have hqP : q = positivePower P hP (1 / 2) := by
    rw [hqdef, hXdef, hXPdef, expUnit_smul_posLog]
  -- the average `X₁` of the conjugates of `X`
  set X₁ := average d m X with hX₁def
  have hX₁mem : X₁ ∈ lieSubmodule G hGc := average_mem hGc hdG hXmem
  have hX₁θ : conjLin d X₁ = X₁ := conjLin_average hdm X
  set Z := X - X₁ with hZdef
  have hZc : Z ∈ commutant G := by
    have h1 : conjLin d X - X ∈ commutant G := by rw [hθX]; exact hWc
    have h2 := Submodule.neg_mem _ (average_sub_mem_commutant hdG hm hdm h1)
    rwa [neg_sub] at h2
  have hZmem : Z ∈ lieSubmodule G hGc := Submodule.sub_mem _ hXmem hX₁mem
  have hX₁Z : Commute X₁ Z := (commute_of_mem_lieSubmodule hGc (mem_commutant.mp hZc) hX₁mem).symm
  have hqdec : q = expUnit 𝕄 X₁ * expUnit 𝕄 Z := by
    have e : X₁ + Z = X := by rw [hZdef]; abel
    rw [hqdef, ← expUnit_add_of_commute hX₁Z, e]
  -- the unitary factor `u = c q⁻¹`
  set u := c * q⁻¹ with hudef
  have hqG : q ∈ G := expUnit_mem_of_mem_lieSubmodule hGc hXmem
  have hq : q.val.PosDef := hqP ▸ positivePower_posDef P hP _
  have hqstar : star q = q := star_eq_self_of_posDef hq
  have hqq : q * q = P := by rw [hqP]; exact positivePower_half_sq P hP
  have huG : u ∈ G := G.mul_mem hc (G.inv_mem hqG)
  have huU : u ∈ unitaryUnits n := by
    rw [mem_unitaryUnits, mem_unitaryGroup_iff']
    have h : star u * u = 1 := by
      rw [hudef, star_mul, star_inv, hqstar]
      calc q⁻¹ * star c * (c * q⁻¹) = q⁻¹ * (star c * c) * q⁻¹ := by simp only [mul_assoc]
        _ = 1 := by rw [← hPdef, ← hqq]; group
    have h' := congrArg Units.val h
    rwa [Units.val_mul, Units.coe_star, Units.val_one] at h'
  have huθ : ∀ Y ∈ lieSubmodule G hGc, conjLin d Y = Y → Commute (u : 𝕄) Y := by
    intro Y hY hYθ
    have hcY := hcθ Y hY hYθ
    have hcY' : Commute ((star c : GL (Fin n) ℂ) : 𝕄) Y := by
      have h1 := hcθ Yᴴ (conjTranspose_mem_lieSubmodule hGc hGs hY)
        (by rw [conjLin_conjTranspose hd, hYθ])
      have h2 := h1.star_star
      rw [star_eq_conjTranspose Yᴴ, conjTranspose_conjTranspose, ← Units.coe_star] at h2
      exact h2
    have hPY : Commute (P : 𝕄) Y := by
      rw [hPdef, Units.val_mul]; exact hcY'.mul_left hcY
    have hqY : Commute (q : 𝕄) Y := by
      apply commute_of_forall_commute_expUnit_smul
      intro t
      have h1 : Commute (P : 𝕄) (expUnit 𝕄 (t • Y) : 𝕄) := by
        rw [coe_expUnit]; exact (hPY.smul_right t).exp_right
      have h2 := commute_positivePower hP (units_commute_iff.mpr h1.symm) (1 / 2)
      rw [← hqP] at h2
      exact (units_commute_iff.mp h2).symm
    rw [hudef, Units.val_mul]
    exact hcY.mul_left hqY.units_inv_left
  -- the twisted commutator of `u`
  set w := expUnit 𝕄 W with hwdef
  have hwc : ∀ g ∈ G, Commute w g := by
    intro g hg
    apply units_commute_iff.mpr
    rw [hwdef, coe_expUnit]
    exact ((mem_commutant.mp hWc) g hg).exp_right.symm
  have hθq : d * q * d⁻¹ = q * w := by
    have e : conjLin d X = X + W := by rw [← hθX]; abel
    rw [hqdef, hwdef, ← expUnit_conjLin, ← expUnit_add_of_commute hXW, e]
  refine ⟨X₁, hX₁mem, hX₁θ, Z, hZmem, hZc, u, ⟨huG, huU⟩, ?_, huθ, ?_⟩
  · rw [hudef, mul_assoc (c * q⁻¹), ← hqdec, inv_mul_cancel_right]
  · have e : d * u * d⁻¹ * u⁻¹ = z⁻¹ * (c * w⁻¹ * c⁻¹) := by
      have h1 : d * u * d⁻¹ = (d * c * d⁻¹) * (d * q * d⁻¹)⁻¹ := by rw [hudef]; group
      rw [h1, hθc, hθq, hudef]; group
    have e2 : c * w⁻¹ * c⁻¹ = w⁻¹ := by rw [← ((hwc c hc).inv_left).eq]; group
    intro g hg
    rw [e, e2]
    exact (hzi g hg).mul_left (hwc g hg).inv_left

/-- The invertible unitary matrices form a compact subset of `GL`. -/
theorem isCompact_unitaryUnits : IsCompact (unitaryUnits n : Set (GL (Fin n) ℂ)) := by
  have hc : IsCompact (unitaryGroup (Fin n) ℂ : Set 𝕄) := by
    apply (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary
    intro U hU i j
    exact mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hU i j)
  have : CompactSpace (unitaryGroup (Fin n) ℂ) := isCompact_iff_compactSpace.mp hc
  let f : unitaryGroup (Fin n) ℂ → GL (Fin n) ℂ := fun u => Unitary.toUnits u
  have hf : Continuous f :=
    Units.continuous_iff.mpr ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩
  have e : (unitaryUnits n : Set (GL (Fin n) ℂ)) = Set.range f := by
    ext g
    constructor
    · intro hg
      exact ⟨⟨g, hg⟩, Units.ext rfl⟩
    · rintro ⟨u, rfl⟩
      exact u.2
  rw [e]
  exact isCompact_range hf

/-- `exp (-Y) = exp(Y)⁻¹`. -/
theorem expUnit_neg (Y : 𝕄) : expUnit 𝕄 (-Y) = (expUnit 𝕄 Y)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← expUnit_add_of_commute (Commute.refl Y).neg_left, neg_add_cancel]
  exact Units.ext (by rw [coe_expUnit]; exact NormedSpace.exp_zero)

/-- The exponential of a skew-Hermitian matrix is unitary. -/
theorem expUnit_mem_unitaryUnits {Y : 𝕄} (hY : Yᴴ = -Y) : expUnit 𝕄 Y ∈ unitaryUnits n := by
  rw [mem_unitaryUnits, mem_unitaryGroup_iff']
  have h : star (expUnit 𝕄 Y) * expUnit 𝕄 Y = 1 := by
    rw [star_expUnit, hY, expUnit_neg, inv_mul_cancel]
  have h' := congrArg Units.val h
  rwa [Units.val_mul, Units.coe_star, Units.val_one] at h'

/-- A real subspace stable under multiplication by `i`, as a complex subspace. -/
def complexLie (𝔤 : Submodule ℝ 𝕄) (h : ∀ X ∈ 𝔤, Complex.I • X ∈ 𝔤) : Submodule ℂ 𝕄 where
  carrier := 𝔤
  add_mem' := 𝔤.add_mem
  zero_mem' := 𝔤.zero_mem
  smul_mem' z X hX := by
    have e : z • X = z.re • X + z.im • (Complex.I • X) := by
      conv_lhs => rw [← Complex.re_add_im z]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    rw [e]
    exact 𝔤.add_mem (𝔤.smul_mem _ hX) (𝔤.smul_mem _ (h X hX))

theorem mem_complexLie {𝔤 : Submodule ℝ 𝕄} {h : ∀ X ∈ 𝔤, Complex.I • X ∈ 𝔤} {X : 𝕄} :
    X ∈ complexLie 𝔤 h ↔ X ∈ 𝔤 := Iff.rfl

/-- **The unitary part.** Let `G` be a closed connected star-stable matrix group whose Lie algebra
`𝔤` is a complex subspace and whose unitary part `K = G ∩ U(n)` is connected, and let `d` be a
unitary matrix of finite order normalizing `G`. An element `u ∈ K` commuting with the `d`-fixed
part of `𝔤`, with `d u d⁻¹ u⁻¹` central in `G`, is `exp(Y₁) exp(Y')` with `Y₁` in the `d`-fixed
part of `𝔤` and `exp(Y')` central in `G`. -/
theorem exists_torus_factor
    {G : Subgroup (GL (Fin n) ℂ)} (hGc : IsClosed (G : Set (GL (Fin n) ℂ)))
    (hGconn : IsConnected (G : Set (GL (Fin n) ℂ))) (hGs : ∀ g ∈ G, star g ∈ G)
    (hKconn : IsConnected ((G ⊓ unitaryUnits n : Subgroup (GL (Fin n) ℂ)) :
      Set (GL (Fin n) ℂ)))
    (hGi : ∀ X ∈ lieSubmodule G hGc, Complex.I • X ∈ lieSubmodule G hGc)
    {d : GL (Fin n) ℂ} (hd : d ∈ unitaryUnits n) {m : ℕ} (hm : 0 < m) (hdm : d ^ m = 1)
    (hdG : ∀ g ∈ G, d * g * d⁻¹ ∈ G) {u : GL (Fin n) ℂ} (hu : u ∈ G ⊓ unitaryUnits n)
    (huθ : ∀ X ∈ lieSubmodule G hGc, conjLin d X = X → Commute (u : 𝕄) X)
    (hucent : ∀ g ∈ G, Commute (d * u * d⁻¹ * u⁻¹) g) :
    ∃ Y₁ ∈ lieSubmodule G hGc, conjLin d Y₁ = Y₁ ∧
      ∃ Y' ∈ lieSubmodule G hGc, (∀ g ∈ G, Commute (expUnit 𝕄 Y') g) ∧
        u = expUnit 𝕄 Y₁ * expUnit 𝕄 Y' := by
  set K := G ⊓ unitaryUnits n with hKdef
  have hKc : IsCompact (K : Set (GL (Fin n) ℂ)) := by
    rw [hKdef, Subgroup.coe_inf]
    exact isCompact_unitaryUnits.inter_left hGc
  have hdK : ∀ k ∈ K, d * k * d⁻¹ ∈ K := fun k hk =>
    ⟨hdG k hk.1, (unitaryUnits n).mul_mem ((unitaryUnits n).mul_mem hd hk.2)
      ((unitaryUnits n).inv_mem hd)⟩
  have hK𝔤 : ∀ X ∈ lieSubmodule K hKc.isClosed, X ∈ lieSubmodule G hGc :=
    fun X hX t => (hX t).1
  have hmemK : ∀ X, X ∈ lieSubmodule K hKc.isClosed ↔ X ∈ lieSubmodule G hGc ∧ Xᴴ = -X := by
    intro X
    constructor
    · intro hX
      exact ⟨hK𝔤 X hX, conjTranspose_eq_neg_of_mem_lieAlgebra inf_le_right hX⟩
    · rintro ⟨hX, hXs⟩ t
      refine ⟨hX t, expUnit_mem_unitaryUnits ?_⟩
      rw [conjTranspose_smul, star_trivial, hXs, smul_neg]
  obtain ⟨𝔱, ht, hθ𝔱, ⟨H₀, hH₀, hH₀θ, hreg⟩, Y, hY, hYu⟩ :=
    exists_fixed_torus K inf_le_right hKc hKconn d hm hdm hdK hu
      (fun X hX hXθ => huθ X (hK𝔤 X hX) hXθ)
  set g := complexLie (lieSubmodule G hGc) hGi with hgdef
  have hskew : OutTorusLattice.skew g = lieSubmodule K hKc.isClosed := by
    ext X
    exact (hmemK X).symm
  have hdinv : ((d⁻¹ : GL (Fin n) ℂ) : 𝕄) = star (d : 𝕄) := by
    rw [coe_inv_of_mem_unitaryUnits hd, star_eq_conjTranspose]
  have hconj : ∀ X : 𝕄, (d : 𝕄) * X * star (d : 𝕄) = conjLin d X := fun X => by
    rw [conjLin_apply, hdinv]
  have hdm' : (d : 𝕄) ^ m = 1 := by rw [← Units.val_pow_eq_pow_val, hdm, Units.val_one]
  have ht' : IsMaximalCommutative (OutTorusLattice.skew g) 𝔱 := by rw [hskew]; exact ht
  obtain ⟨Y₁, hY₁, hY₁θ, hcomm⟩ := OutTorusLattice.exists_fixed g
    (fun X hX Y hY => Langlands.RealReductive.mul_sub_mul_mem_lieSubmodule hGc hX hY)
    (fun X hX => conjTranspose_mem_lieSubmodule hGc hGs hX)
    𝔱 ht' (d : 𝕄) (mem_unitaryUnits.mp hd) m hm hdm'
    (fun X hX => by rw [hconj]; exact conjLin_mem_lieSubmodule hGc hdG hX)
    (fun X hX => by rw [hconj]; exact hθ𝔱 X hX)
    H₀ hH₀ (by rw [hconj]; exact hH₀θ)
    (fun X hX hXH => hreg X ((hmemK X).mpr hX) hXH.symm)
    Y hY (by
      intro X hX
      rw [hconj]
      have hc : Commute (conjLin d Y) (-Y) := (ht.commute _ (hθ𝔱 Y hY) _ hY).neg_right
      have e : expUnit 𝕄 (conjLin d Y - Y) = d * u * d⁻¹ * u⁻¹ := by
        rw [sub_eq_add_neg, expUnit_add_of_commute hc, expUnit_conjLin, expUnit_neg, hYu]
      have h := commute_of_mem_lieSubmodule hGc (fun g hg => (hucent g hg).units_val.symm) hX
      rw [← e, coe_expUnit] at h
      exact h)
  have hY'𝔱 : Y - Y₁ ∈ 𝔱 := 𝔱.sub_mem hY hY₁
  have hY'G : Y - Y₁ ∈ lieSubmodule G hGc := hK𝔤 _ (ht.le hY'𝔱)
  refine ⟨Y₁, hK𝔤 _ (ht.le hY₁), ?_, Y - Y₁, hY'G, ?_, ?_⟩
  · rw [← hconj]
    exact hY₁θ
  · intro k hk
    have hYG : expUnit 𝕄 (Y - Y₁) ∈ G := expUnit_mem_of_mem_lieSubmodule hGc hY'G
    refine (commute_of_forall_commute_expUnit hGc hGconn hYG (fun X hX => ?_) hk).symm
    apply units_commute_iff.mpr
    rw [coe_expUnit, coe_expUnit]
    exact (hcomm X hX).exp_right.symm
  · have e : Y₁ + (Y - Y₁) = Y := by abel
    rw [← expUnit_add_of_commute (ht.commute _ hY₁ _ hY'𝔱), e, hYu]

/-- **The matrix core of the kernel of `Aut(G') → Out(G')`.** Let `G` be a closed connected
star-stable polynomially defined matrix group whose Lie algebra is a complex subspace and whose
unitary part is connected; let `d` be a unitary matrix of finite order normalizing `G`, and let
`G'` be a subgroup containing the exponentials of the `d`-fixed part of the Lie algebra of `G`.
If `c ∈ G` commutes with `G'` and `c d c⁻¹ d⁻¹` is central in `G`, then `c ∈ G' · Z(G)`. -/
theorem exists_mem_inv_mul_central
    {G : Subgroup (GL (Fin n) ℂ)} (hGP : IsPolynomiallyDefined G)
    (hGc : IsClosed (G : Set (GL (Fin n) ℂ))) (hGconn : IsConnected (G : Set (GL (Fin n) ℂ)))
    (hGs : ∀ g ∈ G, star g ∈ G)
    (hKconn : IsConnected ((G ⊓ unitaryUnits n : Subgroup (GL (Fin n) ℂ)) :
      Set (GL (Fin n) ℂ)))
    (hGi : ∀ X ∈ lieSubmodule G hGc, Complex.I • X ∈ lieSubmodule G hGc)
    {d : GL (Fin n) ℂ} (hd : d ∈ unitaryUnits n) {m : ℕ} (hm : 0 < m) (hdm : d ^ m = 1)
    (hdG : ∀ g ∈ G, d * g * d⁻¹ ∈ G) (G' : Subgroup (GL (Fin n) ℂ))
    (hG' : ∀ X ∈ lieSubmodule G hGc, conjLin d X = X → expUnit 𝕄 X ∈ G')
    {c : GL (Fin n) ℂ} (hc : c ∈ G) (hcG' : ∀ y ∈ G', c * y = y * c)
    (hz : c * d * c⁻¹ * d⁻¹ ∈ G) (hzc : ∀ g ∈ G, Commute (c * d * c⁻¹ * d⁻¹) g) :
    ∃ g ∈ G', g⁻¹ * c ∈ G ∧ ∀ y ∈ G, Commute (g⁻¹ * c) y := by
  have hcθ : ∀ X ∈ lieSubmodule G hGc, conjLin d X = X → Commute (c : 𝕄) X := by
    intro X hX hXθ
    apply commute_of_forall_commute_expUnit_smul
    intro t
    have h := hcG' _ (hG' (t • X) (Submodule.smul_mem _ t hX) (by rw [map_smul, hXθ]))
    exact units_commute_iff.mp h
  obtain ⟨X₁, hX₁, hX₁θ, Z, hZ, hZc, u, hu, hcu, huθ, hucent⟩ :=
    exists_unitary_factor hGP hGc hGs hd hm hdm hdG hc hcθ hz hzc
  obtain ⟨Y₁, hY₁, hY₁θ, Y', hY', hY'c, hu'⟩ :=
    exists_torus_factor hGc hGconn hGs hKconn hGi hd hm hdm hdG hu huθ hucent
  refine ⟨expUnit 𝕄 Y₁ * expUnit 𝕄 X₁, G'.mul_mem (hG' Y₁ hY₁ hY₁θ) (hG' X₁ hX₁ hX₁θ), ?_⟩
  have hZG : ∀ g ∈ G, Commute (expUnit 𝕄 Z) g := fun g hg =>
    units_commute_iff.mpr (by
      rw [coe_expUnit]
      exact ((mem_commutant.mp hZc) g hg).exp_right.symm)
  have hX₁G : expUnit 𝕄 X₁ ∈ G := expUnit_mem_of_mem_lieSubmodule hGc hX₁
  have hc' := (hY'c _ hX₁G).eq
  have e : (expUnit 𝕄 Y₁ * expUnit 𝕄 X₁)⁻¹ * c = expUnit 𝕄 Y' * expUnit 𝕄 Z := by
    rw [hcu, hu']
    calc (expUnit 𝕄 Y₁ * expUnit 𝕄 X₁)⁻¹ *
          (expUnit 𝕄 Y₁ * expUnit 𝕄 Y' * expUnit 𝕄 X₁ * expUnit 𝕄 Z)
        = (expUnit 𝕄 X₁)⁻¹ * (expUnit 𝕄 Y' * expUnit 𝕄 X₁) * expUnit 𝕄 Z := by group
      _ = expUnit 𝕄 Y' * expUnit 𝕄 Z := by rw [hc']; group
  rw [e]
  refine ⟨G.mul_mem (expUnit_mem_of_mem_lieSubmodule hGc hY')
    (expUnit_mem_of_mem_lieSubmodule hGc hZ), fun y hy => ?_⟩
  exact (hY'c y hy).mul_left (hZG y hy)

end Langlands.Endoscopy.Data.OutKernel
