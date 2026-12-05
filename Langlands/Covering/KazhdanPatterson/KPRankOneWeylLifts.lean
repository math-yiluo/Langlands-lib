import Langlands.Covering.KazhdanPatterson.KPRankOneComparison
import Langlands.Covering.KazhdanPatterson.KPCentralLiftIntertwiners
import Langlands.BaseChange.GeneralLinearActualModulus
import Langlands.Covering.KazhdanPatterson.KPScalarIntertwiner

/-! # Weyl elements of a simple root on the cover and the rank-one Bruhat decomposition -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation transvectionUnit upperUnipotent)
open GeneralLinear.BlockShape (singletons singletonLevi)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection projection_sectionMap sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

section WeylLift

variable {F : Type u} [Field F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))

/-- The Weyl element `W_t = ũ(t) ũ⁻(-t⁻¹) ũ(t)` of the simple root `(i, i + 1)`, built from the
    upper and lower power lifts. -/
def kpSimpleWeylLift (i : Fin s) (t : Fˣ) : σ.Extension :=
  kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) (t : F) *
    kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm (-((t : F)⁻¹)) *
    kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) (t : F)

/-- The diagonal lift `γ_t` is `g⁻¹ W_t`. -/
theorem kpSimpleResidueChangeLift_eq_inv_mul (g : σ.Extension) (i : Fin s) (t : Fˣ) :
    kpSimpleResidueChangeLift σ g i t = g⁻¹ * kpSimpleWeylLift σ i t := by
  simp only [kpSimpleResidueChangeLift, kpSimpleWeylLift, mul_assoc]

/-- `W_t⁻¹ = W_{-t}`. -/
theorem kpSimpleWeylLift_inv (i : Fin s) (t : Fˣ) :
    (kpSimpleWeylLift σ i t)⁻¹ = kpSimpleWeylLift σ i (-t) := by
  simp only [kpSimpleWeylLift, mul_inv_rev, inv_kpTransvectionPowerLift, Units.val_neg, inv_neg,
    neg_neg, mul_assoc]

/-- Conjugation by an element over a diagonal matrix rescales the parameter of `W_t`. -/
theorem conj_kpSimpleWeylLift_of_diagonal {x : σ.Extension} {d : Fin (s + 1) → Fˣ}
    (hx : projection σ x = diagonalUnits d) (i : Fin s) (t : Fˣ) :
    x * kpSimpleWeylLift σ i t * x⁻¹ =
      kpSimpleWeylLift σ i (d i.castSucc * t * (d i.succ)⁻¹) := by
  have hab := simpleSwap_castSucc_ne_succ i
  have h1 := conj_kpTransvectionPowerLift_of_diagonal σ hx hab (t : F)
  have h2 := conj_kpTransvectionPowerLift_of_diagonal σ hx hab.symm (-((t : F)⁻¹))
  have e : x * kpSimpleWeylLift σ i t * x⁻¹ =
      (x * kpTransvectionPowerLift σ hab (t : F) * x⁻¹) *
        (x * kpTransvectionPowerLift σ hab.symm (-((t : F)⁻¹)) * x⁻¹) *
        (x * kpTransvectionPowerLift σ hab (t : F) * x⁻¹) := by
    simp only [kpSimpleWeylLift]
    group
  rw [e, h1, h2, kpSimpleWeylLift]
  have h3 : ((d i.succ : F) * -((t : F)⁻¹) * (((d i.castSucc)⁻¹ : Fˣ) : F)) =
      -(((d i.castSucc * t * (d i.succ)⁻¹ : Fˣ) : F)⁻¹) := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, inv_inv]
    ring
  rw [h3]
  simp only [Units.val_mul]

/-- The lower power lift of the simple root is the conjugate of the upper one by a lift of the
    simple reflection. -/
theorem kpTransvectionPowerLift_symm_eq_conj {g : σ.Extension} {i : Fin s}
    (hg : projection σ g = permutation (s + 1) F (simpleSwap i)) (a : F) :
    kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm a =
      g * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) a * g⁻¹ := by
  rw [← inv_mul_kpTransvectionPowerLift_symm_mul_of_simpleSwap σ hg a]
  group

/-- A lift of the simple reflection, used only to transport identities. -/
theorem exists_lift_simpleSwap (i : Fin s) :
    ∃ g : σ.Extension, projection σ g = permutation (s + 1) F (simpleSwap i) :=
  ⟨sectionMap σ (permutation (s + 1) F (simpleSwap i)), projection_sectionMap σ _⟩

variable (hn : (n : F) ≠ 0)

include hn in
/-- The upper power lift of the simple root is additive. -/
theorem kpTransvectionPowerLift_simple_mul (i : Fin s) (a b : F) :
    kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) a *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) b =
      kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) (a + b) := by
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  rw [kpTransvectionPowerLift_eq_kpUpperUnipotentLift σ hn hlt a,
    kpTransvectionPowerLift_eq_kpUpperUnipotentLift σ hn hlt b,
    kpTransvectionPowerLift_eq_kpUpperUnipotentLift σ hn hlt (a + b), ← map_mul]
  congr 1
  exact Subtype.ext (transvectionUnit_mul_transvectionUnit hlt.ne a b)

include hn in
/-- The lower power lift of the simple root is additive. -/
theorem kpTransvectionPowerLift_simple_symm_mul (i : Fin s) (a b : F) :
    kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm a *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm b =
      kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm (a + b) := by
  obtain ⟨g, hg⟩ := exists_lift_simpleSwap σ i
  rw [kpTransvectionPowerLift_symm_eq_conj σ hg, kpTransvectionPowerLift_symm_eq_conj σ hg,
    kpTransvectionPowerLift_symm_eq_conj σ hg, ← kpTransvectionPowerLift_simple_mul σ hn]
  group

include hn in
/-- `W_t = g γ_t` lies over the permutation matrix times the diagonal matrix with entries
    `-t⁻¹, t`. -/
theorem projection_kpSimpleWeylLift (i : Fin s) (t : Fˣ) :
    projection σ (kpSimpleWeylLift σ i t) =
      permutation (s + 1) F (simpleSwap i) *
        diagonalUnits (fun j => if j = i.castSucc then -t⁻¹ else if j = i.succ then t else 1) := by
  obtain ⟨g, hg⟩ := exists_lift_simpleSwap σ i
  have h := projection_kpSimpleResidueChangeLift σ hn g i t hg
  rw [kpSimpleResidueChangeLift_eq_inv_mul, map_mul, map_inv, hg] at h
  rw [← h]
  group

include hn in
/-- Conjugating an upper power lift by `W_t` gives a lower one:
    `W_t⁻¹ ũ(a) W_t = ũ⁻(-a t⁻²)`. -/
theorem inv_kpSimpleWeylLift_mul_mul (i : Fin s) (t : Fˣ) (a : F) :
    (kpSimpleWeylLift σ i t)⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) a *
        kpSimpleWeylLift σ i t =
      kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm (-(a * ((t : F) ^ 2)⁻¹)) := by
  classical
  obtain ⟨g, hg⟩ := exists_lift_simpleSwap σ i
  have hW : kpSimpleWeylLift σ i t = g * kpSimpleResidueChangeLift σ g i t := by
    rw [kpSimpleResidueChangeLift_eq_inv_mul]
    group
  set γ := kpSimpleResidueChangeLift σ g i t
  have hγ := projection_kpSimpleResidueChangeLift σ hn g i t hg
  have hγ' : projection σ γ⁻¹ = diagonalUnits
      (fun j => if j = i.castSucc then -t⁻¹ else if j = i.succ then t else 1)⁻¹ := by
    rw [map_inv, hγ, map_inv]
  have hab := simpleSwap_castSucc_ne_succ i
  have h := conj_kpTransvectionPowerLift_of_diagonal σ hγ' hab.symm a
  have e : (kpSimpleWeylLift σ i t)⁻¹ * kpTransvectionPowerLift σ hab a * kpSimpleWeylLift σ i t =
      γ⁻¹ * kpTransvectionPowerLift σ hab.symm a * γ⁻¹⁻¹ := by
    rw [hW, ← inv_mul_kpTransvectionPowerLift_mul_of_simpleSwap σ hg a, inv_inv]
    group
  rw [e, h]
  congr 1
  have hb : ((fun j => if j = i.castSucc then -t⁻¹ else if j = i.succ then t else 1 :
      Fin (s + 1) → Fˣ)⁻¹ i.succ) = t⁻¹ := by
    simp [hab.symm]
  have ha : ((fun j => if j = i.castSucc then -t⁻¹ else if j = i.succ then t else 1 :
      Fin (s + 1) → Fˣ)⁻¹ i.castSucc)⁻¹ = -t⁻¹ := by
    simp
  rw [hb, ha]
  simp only [Units.val_inv_eq_inv_val, Units.val_neg]
  field_simp

include hn in
/-- First rank-one Gauss identity: `ũ(t) = ũ⁻(t⁻¹) W_t ũ⁻(t⁻¹)`. -/
theorem kpTransvectionPowerLift_eq_weyl (i : Fin s) (t : Fˣ) :
    kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) (t : F) =
      kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm ((t : F)⁻¹) *
        kpSimpleWeylLift σ i t *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm ((t : F)⁻¹) := by
  obtain ⟨g, hg⟩ := exists_lift_simpleSwap σ i
  have h := inv_mul_kpTransvectionPowerLift_eq σ hn hg t
  rw [kpSimpleResidueChangeLift_eq_inv_mul] at h
  calc kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) (t : F)
      = g * (g⁻¹ * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) (t : F)) := by group
    _ = g * kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((t : F)⁻¹) * g⁻¹ *
          kpSimpleWeylLift σ i t *
          kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm ((t : F)⁻¹) := by
        rw [h]; group
    _ = _ := by rw [← kpTransvectionPowerLift_symm_eq_conj σ hg]

include hn in
/-- Second rank-one Gauss identity: `ũ⁻(v) = ũ(v⁻¹) W_{-v⁻¹} ũ(v⁻¹)`. -/
theorem kpTransvectionPowerLift_symm_eq_weyl (i : Fin s) (v : Fˣ) :
    kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm (v : F) =
      kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((v : F)⁻¹) *
        kpSimpleWeylLift σ i (-v⁻¹) *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((v : F)⁻¹) := by
  obtain ⟨g, hg⟩ := exists_lift_simpleSwap σ i
  have hab := simpleSwap_castSucc_ne_succ i
  -- `g⁻¹ W_v g = ũ⁻(v) ũ(-v⁻¹) ũ⁻(v) = W_{-v⁻¹}`.
  have hconj : g⁻¹ * kpSimpleWeylLift σ i v * g = kpSimpleWeylLift σ i (-v⁻¹) := by
    have e : g⁻¹ * kpSimpleWeylLift σ i v * g =
        (g⁻¹ * kpTransvectionPowerLift σ hab (v : F) * g) *
          (g⁻¹ * kpTransvectionPowerLift σ hab.symm (-((v : F)⁻¹)) * g) *
          (g⁻¹ * kpTransvectionPowerLift σ hab (v : F) * g) := by
      simp only [kpSimpleWeylLift]
      group
    rw [e, inv_mul_kpTransvectionPowerLift_mul_of_simpleSwap σ hg,
      inv_mul_kpTransvectionPowerLift_symm_mul_of_simpleSwap σ hg]
    have h1 := kpTransvectionPowerLift_eq_weyl σ hn i (-v⁻¹)
    have hv : (((-v⁻¹ : Fˣ) : F))⁻¹ = -(v : F) := by
      simp [Units.val_neg, Units.val_inv_eq_inv_val]
    have hv' : ((-v⁻¹ : Fˣ) : F) = -((v : F)⁻¹) := by
      simp [Units.val_neg, Units.val_inv_eq_inv_val]
    rw [hv, hv'] at h1
    have h0 : kpTransvectionPowerLift σ hab.symm (0 : F) = 1 := by
      have := kpTransvectionPowerLift_simple_symm_mul σ hn i 0 0
      rw [add_zero] at this
      exact mul_eq_left.mp this
    rw [h1]
    have e5 : kpTransvectionPowerLift σ hab.symm (v : F) *
        (kpTransvectionPowerLift σ hab.symm (-(v : F)) * kpSimpleWeylLift σ i (-v⁻¹) *
          kpTransvectionPowerLift σ hab.symm (-(v : F))) *
          kpTransvectionPowerLift σ hab.symm (v : F) =
        (kpTransvectionPowerLift σ hab.symm (v : F) *
            kpTransvectionPowerLift σ hab.symm (-(v : F))) * kpSimpleWeylLift σ i (-v⁻¹) *
          (kpTransvectionPowerLift σ hab.symm (-(v : F)) *
            kpTransvectionPowerLift σ hab.symm (v : F)) := by
      group
    rw [e5, kpTransvectionPowerLift_simple_symm_mul σ hn, kpTransvectionPowerLift_simple_symm_mul σ hn,
      add_neg_cancel, neg_add_cancel, h0, one_mul, mul_one]
  have h := congrArg (fun x => g⁻¹ * x * g) (kpTransvectionPowerLift_eq_weyl σ hn i v)
  rw [inv_mul_kpTransvectionPowerLift_mul_of_simpleSwap σ hg] at h
  rw [h]
  have e : g⁻¹ * (kpTransvectionPowerLift σ hab.symm ((v : F)⁻¹) * kpSimpleWeylLift σ i v *
        kpTransvectionPowerLift σ hab.symm ((v : F)⁻¹)) * g =
      (g⁻¹ * kpTransvectionPowerLift σ hab.symm ((v : F)⁻¹) * g) *
        (g⁻¹ * kpSimpleWeylLift σ i v * g) *
        (g⁻¹ * kpTransvectionPowerLift σ hab.symm ((v : F)⁻¹) * g) := by group
  rw [e, hconj, inv_mul_kpTransvectionPowerLift_symm_mul_of_simpleSwap σ hg]

include hn in
/-- **Rank-one Bruhat decomposition on the cover.** For `t ≠ 0` and `p = 1 + u t ≠ 0`,
    `ũ⁻(u) ũ(t) = ũ(t/p) (W_{-t/p} W_t) ũ⁻(u/p)`. -/
theorem kpTransvectionPowerLift_symm_mul_eq (i : Fin s) (u : F) (t p : Fˣ)
    (hp : (p : F) = 1 + u * t) :
    kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm u *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) (t : F) =
      kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i) ((t / p : Fˣ) : F) *
        (kpSimpleWeylLift σ i (-(t / p)) * kpSimpleWeylLift σ i t) *
        kpTransvectionPowerLift σ (simpleSwap_castSucc_ne_succ i).symm (u / (p : F)) := by
  have hab := simpleSwap_castSucc_ne_succ i
  have ht : (t : F) ≠ 0 := t.ne_zero
  have hp0 : (p : F) ≠ 0 := p.ne_zero
  -- `ũ⁻(u) ũ⁻(t⁻¹) = ũ⁻(p/t)`.
  have e1 : u + (t : F)⁻¹ = ((p / t : Fˣ) : F) := by
    rw [Units.val_div_eq_div_val, hp]
    field_simp
    ring
  have G2 := kpTransvectionPowerLift_symm_eq_weyl σ hn i (p / t)
  have e2 : ((p / t : Fˣ) : F)⁻¹ = ((t / p : Fˣ) : F) := by
    simp [Units.val_div_eq_div_val]
  have e3 : -(p / t)⁻¹ = -(t / p) := by rw [inv_div]
  rw [e2, e3] at G2
  -- `ũ(t/p) W_t = W_t ũ⁻(-1/(t p))`.
  have G3 := inv_kpSimpleWeylLift_mul_mul σ hn i t ((t / p : Fˣ) : F)
  have G3' : kpTransvectionPowerLift σ hab ((t / p : Fˣ) : F) * kpSimpleWeylLift σ i t =
      kpSimpleWeylLift σ i t * kpTransvectionPowerLift σ hab.symm
        (-(((t / p : Fˣ) : F) * ((t : F) ^ 2)⁻¹)) := by
    rw [← G3]
    group
  have e4 : -(((t / p : Fˣ) : F) * ((t : F) ^ 2)⁻¹) + (t : F)⁻¹ = u / (p : F) := by
    rw [Units.val_div_eq_div_val]
    have hu : u = ((p : F) - 1) / (t : F) := by
      rw [hp]
      field_simp
      ring
    rw [hu]
    field_simp
    ring
  calc kpTransvectionPowerLift σ hab.symm u * kpTransvectionPowerLift σ hab (t : F)
      = kpTransvectionPowerLift σ hab.symm u *
          (kpTransvectionPowerLift σ hab.symm ((t : F)⁻¹) * kpSimpleWeylLift σ i t *
            kpTransvectionPowerLift σ hab.symm ((t : F)⁻¹)) := by
        rw [← kpTransvectionPowerLift_eq_weyl σ hn i t]
    _ = kpTransvectionPowerLift σ hab.symm ((p / t : Fˣ) : F) * kpSimpleWeylLift σ i t *
          kpTransvectionPowerLift σ hab.symm ((t : F)⁻¹) := by
        rw [← e1, ← kpTransvectionPowerLift_simple_symm_mul σ hn]
        group
    _ = kpTransvectionPowerLift σ hab ((t / p : Fˣ) : F) * kpSimpleWeylLift σ i (-(t / p)) *
          (kpTransvectionPowerLift σ hab ((t / p : Fˣ) : F) * kpSimpleWeylLift σ i t) *
          kpTransvectionPowerLift σ hab.symm ((t : F)⁻¹) := by
        rw [G2]
        group
    _ = _ := by
        rw [G3', ← e4, ← kpTransvectionPowerLift_simple_symm_mul σ hn]
        group

end WeylLift

section PowerScaling

variable {F : Type u} [Field F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
  (hn : (n : F) ≠ 0)

local notation "T̃" => leviPreimage (singletons (s + 1)) σ

omit [Field F] in
/-- The Weyl pullback along the simple reflection exchanges the two coroots of the simple
    root. -/
theorem kpDiagonalWeylPullback_simpleSwap_kpRootDiagonal {F : Type u} [Field F] (i : Fin s)
    (y : Fˣ) :
    kpDiagonalWeylPullback (simpleSwap i) (kpRootDiagonal (F := F) i.succ i.castSucc y) =
      kpRootDiagonal i.castSucc i.succ y := by
  have h1 := kpDiagonalWeylPullback_swap_mulSingle (s := s) (a := i.castSucc) (b := i.succ) y
  have h2 := kpDiagonalWeylPullback_swap_mulSingle (s := s) (a := i.succ) (b := i.castSucc) y
  rw [Equiv.swap_comm] at h2
  simp only [kpRootDiagonal, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.mulSingle_apply,
    map_mul, map_inv, simpleSwap, h1, h2]

include hn in
/-- Scaling of the Weyl element: `W_{yⁿ t}` is `W_t` multiplied by the central power section of
    the coroot of `(i, i + 1)` at `y`. -/
theorem kpSimpleWeylLift_pow_mul (i : Fin s) (y t : Fˣ) :
    kpSimpleWeylLift σ i (y ^ n * t) =
      ((kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal i.castSucc i.succ y)).val :
        σ.Extension) * kpSimpleWeylLift σ i t := by
  obtain ⟨g, hg⟩ := exists_lift_simpleSwap σ i
  have h := kpSimpleResidueChangeLift_pow_mul σ H c hA hσ hn hg y t
  rw [kpSimpleResidueChangeLift_eq_inv_mul, kpSimpleResidueChangeLift_eq_inv_mul] at h
  have hg' : projection σ g⁻¹ = permutation (s + 1) F (simpleSwap i) := by
    rw [map_inv, hg, ← map_inv, simpleSwap, Equiv.swap_inv]
  have hw : g⁻¹⁻¹ * ((kpTorusPowerSection σ H c n hA hσ
        (kpRootDiagonal i.succ i.castSucc y)).val : σ.Extension) * g⁻¹ =
      ((kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal i.castSucc i.succ y)).val :
        σ.Extension) := by
    have h' := congrArg (fun φ => (((φ (kpRootDiagonal i.succ i.castSucc y) :
      Subgroup.center T̃).val : T̃) : σ.Extension))
      (kpTorusPowerSection_weyl σ H c n hA hσ hg')
    simp only [MonoidHom.comp_apply, kpDiagonalWeylPullback_simpleSwap_kpRootDiagonal] at h'
    exact h'
  rw [inv_inv] at hw
  calc kpSimpleWeylLift σ i (y ^ n * t)
      = g * (g⁻¹ * kpSimpleWeylLift σ i (y ^ n * t)) := by group
    _ = (g * ((kpTorusPowerSection σ H c n hA hσ
          (kpRootDiagonal i.succ i.castSucc y)).val : σ.Extension) * g⁻¹) *
          kpSimpleWeylLift σ i t := by rw [h]; group
    _ = _ := by rw [hw]

include hn in
/-- If `p⁻¹ = wⁿ`, the torus element `W_{-t/p} W_t` is the central power section of the coroot
    of `(i, i + 1)` at `w`. -/
theorem kpSimpleWeylLift_mul_of_inv_eq_pow (i : Fin s) (t p w : Fˣ) (hp : p⁻¹ = w ^ n) :
    kpSimpleWeylLift σ i (-(t / p)) * kpSimpleWeylLift σ i t =
      ((kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal i.castSucc i.succ w)).val :
        σ.Extension) := by
  have e : -(t / p) = w ^ n * (-t) := by
    rw [div_eq_mul_inv, hp, mul_neg, mul_comm t]
  rw [e, kpSimpleWeylLift_pow_mul σ H c hA hσ hn, mul_assoc, ← kpSimpleWeylLift_inv,
    inv_mul_cancel, mul_one]

end PowerScaling

section Torus

variable {F : Type u} [Field F] {s n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
  (hn : (n : F) ≠ 0)

local notation "T̃" => leviPreimage (singletons (s + 1)) σ

/-- An element of the cover over a diagonal matrix, as an element of the covered torus. -/
def torusOfProjection (x : σ.Extension) (d : Fin (s + 1) → Fˣ)
    (hx : projection σ x = diagonalUnits d) : T̃ :=
  ⟨x, ⟨singletonLevi F d, by
    rw [hx]
    exact Units.ext (by rw [GeneralLinear.BlockShape.leviEmbedding_singletonLevi_val,
      GeneralLinear.Iwasawa.diagonalUnits_val])⟩⟩

theorem torusOfProjection_coe (x : σ.Extension) (d : Fin (s + 1) → Fˣ)
    (hx : projection σ x = diagonalUnits d) :
    ((torusOfProjection σ x d hx : T̃) : σ.Extension) = x := rfl

theorem torusUnits_torusOfProjection (x : σ.Extension) (d : Fin (s + 1) → Fˣ)
    (hx : projection σ x = diagonalUnits d) : torusUnits σ (torusOfProjection σ x d hx) = d :=
  torusUnits_eq_of_projection_eq σ hx

include hn in
/-- `W_{-t/p} W_t` lies over the coroot of `(i, i + 1)` at `p⁻¹`. -/
theorem projection_kpSimpleWeylLift_mul (i : Fin s) (t p : Fˣ) :
    projection σ (kpSimpleWeylLift σ i (-(t / p)) * kpSimpleWeylLift σ i t) =
      diagonalUnits (kpRootDiagonal i.castSucc i.succ p⁻¹) := by
  classical
  have hab := simpleSwap_castSucc_ne_succ i
  have hperm : permutation (s + 1) F (simpleSwap i) * permutation (s + 1) F (simpleSwap i) = 1 := by
    rw [← map_mul, simpleSwap, Equiv.swap_mul_self, map_one]
  rw [map_mul, projection_kpSimpleWeylLift σ hn, projection_kpSimpleWeylLift σ hn, ← mul_assoc,
    GeneralLinear.permutation_mul_diagonalUnits, mul_assoc (diagonalUnits _), hperm, mul_one,
    ← map_mul]
  congr 1
  funext j
  have hsw : (simpleSwap i)⁻¹ = Equiv.swap i.castSucc i.succ := by rw [simpleSwap, Equiv.swap_inv]
  simp only [Pi.mul_apply, hsw]
  rw [kpRootDiagonal_apply hab]
  by_cases ha : j = i.castSucc
  · subst ha
    apply Units.ext
    simp [hab.symm, Units.val_div_eq_div_val]
    field_simp
  · by_cases hb : j = i.succ
    · subst hb
      apply Units.ext
      simp [hab.symm]
    · simp [Equiv.swap_apply_of_ne_of_ne ha hb, ha, hb]

/-- The torus element `W_{-t/p} W_t` of the covered torus. -/
def kpSimpleWeylTorus (i : Fin s) (t p : Fˣ) : T̃ :=
  torusOfProjection σ (kpSimpleWeylLift σ i (-(t / p)) * kpSimpleWeylLift σ i t)
    (kpRootDiagonal i.castSucc i.succ p⁻¹) (projection_kpSimpleWeylLift_mul σ hn i t p)

theorem torusUnits_kpSimpleWeylTorus (i : Fin s) (t p : Fˣ) :
    torusUnits σ (kpSimpleWeylTorus σ hn i t p) = kpRootDiagonal i.castSucc i.succ p⁻¹ :=
  torusUnits_torusOfProjection σ _ _ _

/-- The element of the covered torus over the diagonal matrix with `d` in position `i` and `1`
    elsewhere, given by the cocycle section. -/
def kpCoordinateTorus (a : Fin (s + 1)) (d : Fˣ) : T̃ :=
  torusOfProjection σ (sectionMap σ (diagonalUnits (Pi.mulSingle a d))) (Pi.mulSingle a d)
    (projection_sectionMap σ _)

/-- Dilation of the parameters of `W_{-t/p} W_t` by `d` is conjugation by the coordinate torus
    element at `i` with value `d`. -/
theorem kpSimpleWeylTorus_mul_left (i : Fin s) (d t p : Fˣ) :
    ((kpSimpleWeylTorus σ hn i (d * t) p : T̃) : σ.Extension) =
      ((kpCoordinateTorus σ i.castSucc d : T̃) : σ.Extension) *
        (kpSimpleWeylTorus σ hn i t p : T̃) *
        ((kpCoordinateTorus σ i.castSucc d : T̃) : σ.Extension)⁻¹ := by
  classical
  have hab := simpleSwap_castSucc_ne_succ i
  have hx : projection σ ((kpCoordinateTorus σ i.castSucc d : T̃) : σ.Extension) =
      diagonalUnits (Pi.mulSingle i.castSucc d) := projection_sectionMap σ _
  have hconj (v : Fˣ) := conj_kpSimpleWeylLift_of_diagonal σ hx i v
  simp only [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hab.symm, inv_one, mul_one] at hconj
  change kpSimpleWeylLift σ i (-(d * t / p)) * kpSimpleWeylLift σ i (d * t) =
    ((kpCoordinateTorus σ i.castSucc d : T̃) : σ.Extension) *
      (kpSimpleWeylLift σ i (-(t / p)) * kpSimpleWeylLift σ i t) *
      ((kpCoordinateTorus σ i.castSucc d : T̃) : σ.Extension)⁻¹
  have e : -(d * t / p) = d * -(t / p) := by rw [mul_div_assoc, mul_neg]
  rw [e, ← hconj, ← hconj]
  group

end Torus

section ScalarValues

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {s n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin (s + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

local notation "T̃" => leviPreimage (singletons (s + 1)) σ
local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

/-- Scalar values at the central power section of the simple coroot:
    `S(P(α^∨(w)) y) = |w|ⁿ χ(w) S(y)` with `χ` the root power character. -/
theorem KPPrincipalSeriesCharacter.scalarValue_kpTorusPowerSection_mul
    (P : KPPrincipalSeriesCharacter σ D ε) (f : letI := D.topology; (P.principalSeries hn).obj)
    (i : Fin s) (w : Fˣ) (y : σ.Extension) :
    P.scalarValue hn f (((kpTorusPowerSection σ H c n hA hσ
        (kpRootDiagonal i.castSucc i.succ w)).val : σ.Extension) * y) =
      (absF (w : F) : ℂ) ^ n *
        (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.castSucc i.succ w : ℂ) *
        P.scalarValue hn f y := by
  set m := kpTorusPowerSection σ H c n hA hσ (kpRootDiagonal i.castSucc i.succ w) with hm
  have hmS : m.val ∈ P.subgroup := P.maximal.center_le m.property
  have hω : (P.character ⟨m.val, hmS⟩ : ℂ) =
      kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.castSucc i.succ w := rfl
  have hproj : projection σ m.val.val =
      diagonalUnits (kpRootDiagonal i.castSucc i.succ (w ^ n)) := by
    have h1 : projection σ m.val.val =
        diagonalUnits (kpRootDiagonal i.castSucc i.succ w ^ n) := projection_sectionMap σ _
    rw [h1, map_pow (kpRootDiagonal i.castSucc i.succ)]
  have hmod := kpTorusModulus_of_kpRootDiagonal σ hn D m.val (w ^ n) hproj
  have hhalf : (((kpTorusHalfModulus σ D hn m.val : NNReal) : ℝ) : ℂ) = (absF (w : F) : ℂ) ^ n := by
    rw [kpTorusHalfModulus_val, hmod, NNReal.sqrt_sq]
    have h2 : (((LocalFieldData.ofInstances F).normalizedAbsUnits (w ^ n) : NNReal) : ℝ) =
        absF (((w ^ n : Fˣ)) : F) := by
      rw [LocalFieldData.normalizedAbsUnits_coe,
        BaseChange.GeneralLinearActual.normalizedAbs_ofInstances]
    rw [h2, Units.val_pow_eq_pow_val, map_pow]
    push_cast
    rfl
  refine (P.scalarValue_mul hn f ⟨m.val, hmS⟩ y).trans ?_
  rw [hω, hhalf]

include hσ in
/-- Dilating the parameters of the torus element `W_{-t/p} W_t` by `d` multiplies scalar values
    by `ε(H(p⁻¹, d))`. -/
theorem KPPrincipalSeriesCharacter.scalarValue_kpSimpleWeylTorus_mul_left
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (P : KPPrincipalSeriesCharacter σ D ε)
    (f : letI := D.topology; (P.principalSeries hn).obj) (i : Fin s) (d t p : Fˣ)
    (y : σ.Extension) :
    P.scalarValue hn f (((kpSimpleWeylTorus σ hn i (d * t) p : T̃) : σ.Extension) * y) =
      (ε.val (H p⁻¹ d) : ℂ) *
        P.scalarValue hn f (((kpSimpleWeylTorus σ hn i t p : T̃) : σ.Extension) * y) := by
  classical
  have hab := simpleSwap_castSucc_ne_succ i
  rw [kpSimpleWeylTorus_mul_left σ hn i d t p,
    mul_mul_inv_eq_inl_mul σ H c hσ (kpCoordinateTorus σ i.castSucc d)
      (kpSimpleWeylTorus σ hn i t p),
    torusUnits_kpSimpleWeylTorus, kpCoordinateTorus, torusUnits_torusOfProjection,
    torusCommutatorPairing_flip c H, torusCommutatorPairing_kpRootDiagonal c H hskew, mul_assoc,
    KPPrincipalSeriesCharacter.scalarValue_inl_mul hn]
  congr 2
  simp [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hab.symm, map_inv]

end ScalarValues

end Langlands.KazhdanPatterson
