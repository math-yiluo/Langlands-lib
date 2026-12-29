import Langlands.Endoscopy.Rigid.Global.FiniteLocalComparisonStatement

/-! # Weighted products for the finite localization calculation -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index.LocalCup

open Galois Numerator LevelPoints

universe u

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F) (v : Place F)

local notation "K" => AlgebraicClosure (Completion v)
local notation "Q" => i.level.Quot
local notation "S" => {u // u ∈ i.places}
local notation "Γ" => Gal(K/Completion v)
local notation "D" => Level.Quot (i.atPlace ι v)
local notation "j" => i.incl ι v
local notation "n" => i.level.order.val

/-- Restriction to the local group followed by projection to the global quotient. -/
def res : Γ →* Q := i.quotient.comp (decomp ι v).toMonoidHom

/-- Entries indexed by the translated position and the base place. -/
abbrev Table := Q → S → Kˣ

/-- Change the argument and the scalar under the local action. -/
def translate (σ : Γ) (x : Table i v) : Table i v :=
  fun q u => σ • x ((res ι i v σ)⁻¹ * q) u

/-- Pair any table with chosen numerators. For torsion entries this is additive
in the character as well. -/
def weight (φ : M ι i) : Table i v →* Kˣ where
  toFun x := ∏ q : Q, ∏ u : S, x q u ^ num i.level.order (φ.val u.val q)
  map_one' := Finset.prod_eq_one fun _ _ => Finset.prod_eq_one fun _ _ => one_pow _
  map_mul' x y := by simp only [Pi.mul_apply, mul_pow, Finset.prod_mul_distrib]

variable {ι i v}

local notation "p" => res ι i v

theorem weight_apply (φ : M ι i) (x : Table i v) :
    weight ι i v φ x = ∏ q : Q, ∏ u : S, x q u ^ num i.level.order (φ.val u.val q) := rfl

theorem weight_add {x : Table i v} (hx : ∀ q u, x q u ^ n = 1) (φ ψ : M ι i) :
    weight ι i v (φ + ψ) x = weight ι i v φ x * weight ι i v ψ x := by
  simp only [weight_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => Finset.prod_congr rfl fun u _ => ?_
  rw [← pow_add]
  apply Numerator.pow_eq (hx q u)
  rw [map_add, fraction_num ((φ + ψ).property.2.1 _ _), fraction_num (φ.property.2.1 _ _),
    fraction_num (ψ.property.2.1 _ _)]
  rfl

/-- The point corresponding to a table of roots of unity, transported back to
geometric points over the global closure. -/
def point (ι : PlaceEmbeddings F (AlgebraicClosure F)) (x : Table i v)
    (hx : ∀ q u, x q u ^ n = 1) : LevelPoints ι i (AlgebraicClosure F) :=
  (extendEquiv ι i v).symm (ofEval (fun φ => weight ι i v φ x) (by
    have h := weight_add hx (0 : M ι i) 0
    rw [add_zero] at h
    exact mul_left_cancel ((mul_one _).trans h).symm) (weight_add hx))

theorem extend_point (x : Table i v) (hx : ∀ q u, x q u ^ n = 1) (φ : M ι i) :
    (extendEquiv ι i v (point ι x hx)).eval φ = weight ι i v φ x := by
  rw [point, MulEquiv.apply_symm_apply]
  rfl

/-- Pairing with a translated table is the translated point. -/
theorem extend_smul_point (σ : Γ) (x : Table i v) (hx : ∀ q u, x q u ^ n = 1) (φ : M ι i) :
    (extendEquiv ι i v (decomp ι v σ • point ι x hx)).eval φ =
      weight ι i v φ (translate ι i v σ x) := by
  have h : (extendEquiv ι i v (decomp ι v σ • point ι x hx)).eval φ =
      σ • (extendEquiv ι i v (point ι x hx)).eval ((decomp ι v σ)⁻¹ • φ) :=
    Units.ext (decompositionHom_apply (embedding ι v) σ _)
  rw [h, extend_point, weight_apply, weight_apply, Finset.smul_prod']
  apply Fintype.prod_equiv (Equiv.mulLeft (p σ))
  intro q
  rw [Finset.smul_prod']
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [M.smul_val, inv_inv, smul_pow']
  change (σ • x q u) ^ num i.level.order (φ.val u.val (p σ * q)) =
    (σ • x ((p σ)⁻¹ * (p σ * q)) u) ^ num i.level.order (φ.val u.val (p σ * q))
  rw [inv_mul_cancel_left]

open private prod_num_eq_one prod_eq_one_of_cosets from Langlands.Endoscopy.Rigid.Global.IdentityPairing

/-- The augmentation in the place variable kills the common denominator. -/
theorem weight_column (φ : M ι i) (a : Q → Kˣ) (ha : ∀ q, a q ^ n = 1) :
    weight ι i v φ (fun q _ => a q) = 1 := by
  rw [weight_apply]
  refine Finset.prod_eq_one fun q _ => prod_num_eq_one («n» := i.level.order) (ha q)
    (fun u : S => φ.val u.val q) (fun u => φ.property.2.1 u.val q) ?_
  exact (Finset.sum_coe_sort i.places fun u => φ.val u q).trans (φ.property.2.2.2 q)

/-- The other augmentation kills any table constant along the fibres above places. -/
theorem weight_cosets (φ : M ι i) (x : Table i v) (hx : ∀ q u, x q u ^ n = 1)
    (hc : ∀ q (u : S) d, x (q * i.incl ι u.val d) u = x q u) : weight ι i v φ x = 1 := by
  rw [weight_apply, Finset.prod_comm]
  refine Finset.prod_eq_one fun u _ => prod_eq_one_of_cosets _ (i.incl_injective ι u.val) _ ?_
  intro q
  simp only [hc]
  exact prod_num_eq_one («n» := i.level.order) (hx q u)
    (fun d => φ.val u.val (q * i.incl ι u.val d)) (fun _ => φ.property.2.1 _ _)
    (φ.property.2.2.1 u.val q)

variable (ι i v)

open Classical in
/-- Extension by the identity off the place and its decomposition subgroup. -/
def spread (f : LevelMaps (i.atPlace ι v)) : Table i v :=
  fun q u => if u.val = v then Function.extend (i.incl ι v) f (fun _ => 1) q else 1

variable {ι i v}

theorem spread_at (f : LevelMaps (i.atPlace ι v)) (d : D) (u : S) (hu : u.val = v) :
    spread ι i v f (j d) u = f d := by
  rw [spread, ite_eq_left hu]
  exact (i.incl_injective ι v).extend_apply f (fun _ => 1) d

theorem spread_off (f : LevelMaps (i.atPlace ι v)) (q : Q) (u : S)
    (h : ¬(u.val = v ∧ q ∈ (j).range)) : spread ι i v f q u = 1 := by
  rw [spread]
  split
  · rename_i he
    exact Function.extend_apply' _ _ _ (fun hx => h ⟨he, hx⟩)
  · rfl

/-- The weight of the table of a local representative is the localized character. -/
theorem weight_spread (φ : M ι i) (f : levelR (i.atPlace ι v)) :
    weight ι i v φ (spread ι i v f.val) = evalU (localize ι i v φ) (QuotientGroup.mk f) := by
  classical
  rw [weight_apply, Finset.prod_comm]
  by_cases hv : v ∈ i.places
  · rw [Finset.prod_eq_single_of_mem (⟨v,hv⟩ : S) (Finset.mem_univ _)]
    · rw [evalU_mk]
      let t (q : Q) := spread ι i v f.val q ⟨v,hv⟩ ^ num i.level.order (φ.val v q)
      change ∏ q, t q = _
      have ht : ∏ q, t q = ∏ q ∈ Finset.univ.image (i.incl ι v), t q := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun q _ hq => ?_
        have hn : q ∉ (j).range := fun ⟨d,hd⟩ => hq (Finset.mem_image.mpr ⟨d,Finset.mem_univ _,hd⟩)
        unfold t
        rw [spread_off f.val q ⟨v,hv⟩ (fun h => hn h.2), one_pow]
      rw [ht, Finset.prod_image (i.incl_injective ι v).injOn]
      exact Finset.prod_congr rfl fun d _ => congrArg (· ^ num i.level.order (φ.val v (j d)))
        (spread_at f.val d ⟨v,hv⟩ rfl)
    · intro u _ hne
      refine Finset.prod_eq_one fun q _ => ?_
      rw [spread_off f.val q u (fun h => hne (Subtype.ext h.1)), one_pow]
  · rw [localize_outside _ hv, evalU_zero]
    refine Finset.prod_eq_one fun u _ => Finset.prod_eq_one fun q _ => ?_
    rw [spread_off f.val q u (fun h => hv (h.1 ▸ u.property)), one_pow]

end Langlands.Endoscopy.Rigid.Global.Index.LocalCup
