import Langlands.Covering.KazhdanPatterson.KPSectionLongestPolynomial
import Langlands.Covering.KazhdanPatterson.KPSphericalRecursionCriterion

/-! # Isolating the longest cell by spherical averages -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.Longest

open GeneralLinear GeneralLinear.PositiveSpherical Conductor Multiplicative Filter _root_.Topology
open CoverSphericalModel

variable {m : ℕ}
local notation "B" => Multiplicative (Fin (m + 1) → ℤ)
local notation "X" => Multiplicative (Fin (m + 1) → ℤ) →* ℂˣ
local notation "W" => Equiv.Perm (Fin (m+1))
local notation "R" => Finset (Fin (m+1) × Fin (m+1))

/-- The coordinate values of a lattice character. -/
def coord (z : X) (i : Fin (m+1)) : ℂ := z (ofAdd (Pi.single i 1))

theorem coord_ne_zero (z : X) (i : Fin (m+1)) : coord z i ≠ 0 := Units.ne_zero _

/-- Permute the coordinates of a character. -/
def permute (z : X) (p : W) : X where
  toFun b := z (ofAdd (fun i => toAdd b (p⁻¹ i)))
  map_one' := map_one z
  map_mul' _ _ := map_mul z _ _

@[simp] theorem permute_one (z : X) : permute z 1 = z := rfl

@[simp] theorem coord_permute (z : X) (p : W) (i : Fin (m+1)) :
    coord (permute z p) i = coord z (p i) := by
  have he : (fun j => (Pi.single i 1 : Fin (m+1) → ℤ) (p⁻¹ j)) = Pi.single (p i) 1 := by
    funext j
    simp only [Pi.single_apply, Equiv.Perm.inv_eq_iff_eq]
  change (z (ofAdd (fun j => (Pi.single i 1 : Fin (m+1) → ℤ) (p⁻¹ j))) : ℂ) = _
  rw [he]
  rfl

theorem root_coord (z : X) (i j : Fin (m+1)) :
    (z (latticeRoot i j) : ℂ) = coord z i / coord z j := by
  have he : latticeRoot i j = (ofAdd (Pi.single i 1) : B) * (ofAdd (Pi.single j 1))⁻¹ := by
    simp [latticeRoot, ← ofAdd_neg, ← ofAdd_add, Pi.single_neg]
  rw [he, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
  rfl

/-- Common exponent added to all monomials. -/
def shift (m : ℕ) (i : Fin (m+1)) : ℤ :=
  ((m : ℤ) - i.val) * (pairs (m+1)).card

private def inc (s : R) : Fin (m+1) → ℤ := ∑ x ∈ s, Pi.single x.2.rev 1

private theorem inc_bound (s : R) (hs : s ⊆ pairs (m+1)) (i : Fin (m+1)) :
    0 ≤ inc s i ∧ inc s i ≤ ((pairs (m+1)).card : ℤ) := by
  rw [inc, Finset.sum_apply]
  constructor
  · exact Finset.sum_nonneg fun x _ => by simp [Pi.single_apply]; split <;> simp
  calc
    _ ≤ ∑ _x ∈ s, (1 : ℤ) := Finset.sum_le_sum fun x _ => by
      simp [Pi.single_apply]; split <;> simp
    _ = (s.card : ℤ) := by simp
    _ ≤ _ := by exact_mod_cast Finset.card_le_card hs

/-- A shift into the dominant chamber of the exponent indexed by a subset of pairs. -/
def weight (s : R) : SphericalDominantExponents m := by
  by_cases hs : s ⊆ pairs (m+1)
  · refine ⟨shift m + inc s, ?_, ?_⟩
    · intro i j hij
      rcases hij.eq_or_lt with rfl | h
      · exact le_rfl
      have hm : ((m : ℤ) - j.val + 1) * (pairs (m+1)).card ≤
          ((m : ℤ) - i.val) * (pairs (m+1)).card :=
        mul_le_mul_of_nonneg_right (by omega) (by positivity)
      rw [add_mul, one_mul] at hm
      simp only [Pi.add_apply, shift]
      have hi := (inc_bound s hs i).1
      have hj := (inc_bound s hs j).2
      omega
    · simp only [Pi.add_apply, shift, Fin.val_last, sub_self, zero_mul, zero_add, inc,
        Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro x hx
      have hx' := mem_pairs.mp (hs hx)
      have hne : Fin.last m ≠ x.2.rev := by
        intro he
        have he' := congrArg Fin.val he
        simp only [Fin.val_last, Fin.val_rev] at he'
        omega
      simp [hne]
  · exact ⟨0, fun _ _ _ => le_rfl, rfl⟩

private theorem weight_eq (s : R) (hs : s ⊆ pairs (m+1)) :
    (weight s).val = shift m + inc s := by simp [weight, hs]

/-- Coefficients in the shifted product of linear factors. -/
def coeff (z : X) (s : R) : ℂ := ∏ x ∈ pairs (m+1) \ s, -coord z x.1

private theorem weight_sum (z : X) (p : W) :
    ∑ s ∈ (pairs (m+1)).powerset, coeff z s * (permute z p (ofAdd (weight s).val) : ℂ) =
      (permute z p (ofAdd (shift m)) : ℂ) * mask (coord z) p := by
  unfold mask
  simp only [sub_eq_add_neg]
  rw [Finset.prod_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [weight_eq s (Finset.mem_powerset.mp hs), ofAdd_add, map_mul, Units.val_mul, inc,
    ofAdd_sum, map_prod, Units.coe_prod]
  have h (x : Fin (m+1) × Fin (m+1)) :
      (permute z p (ofAdd (Pi.single x.2.rev 1)) : ℂ) = coord z (p x.2.rev) :=
    coord_permute z p _
  simp_rw [h]
  unfold coeff
  ring

theorem coord_continuous (z : X) (i j k : Fin (m+1)) :
    Continuous (fun t : ℝ => coord (z * rootPerturb i j t) k) := by
  simp only [coord, MonoidHom.mul_apply, Units.val_mul, rootPerturb, MonoidHom.coe_mk,
    OneHom.coe_mk, Units.val_mk0]
  fun_prop

theorem permute_perturb (z : X) (p : W) (i j : Fin (m+1)) (t : ℝ) :
    permute (z * rootPerturb (p i) (p j) t) p = permute z p * rootPerturb i j t := by
  ext b
  simp [permute, rootPerturb]

theorem permute_swap (z : X) (p : W) (i j : Fin (m+1)) :
    permute z (p * simpleReflection i j) = (permute z p).comp (latticeSwap i j) := by
  ext b
  simp only [permute, mul_inv_rev, simpleReflection,
    Equiv.swap_inv, Equiv.Perm.mul_apply]
  rfl

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E C : Type*} [Group E] [Group C] (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
  (U : SphericalDominantExponents m →
    Subgroup (integralSubgroup (ValuativeRel.valuation F).integer m))
  [∀ b, (U b).FiniteIndex]

local notation "q" => (LocalField.residueCardinality F : ℂ)
local notation "L" => permutationInversionCount (m+1)

/-- A finite linear combination of congruence averages of spherical translates. -/
def average (z : X) (p w : W) : ℂ :=
  ∑ s ∈ (pairs (m+1)).powerset, coeff z s *
    M.permAverage (weight s) (U (weight s)) (permute z p) w

private theorem continuous_average (z : X) (p w : W) (i j : Fin (m+1)) :
    Continuous (fun t : ℝ => average M U (z * rootPerturb (p i) (p j) t) p w) := by
  unfold average
  simp_rw [permute_perturb]
  apply continuous_finsetSum
  intro s _
  apply Continuous.mul _ (M.continuous_permAverage _ _ _ _ _ _)
  apply continuous_finsetProd
  exact fun x _ => (coord_continuous z _ _ x.1).neg

private theorem average_one (ho : FML.ord F (M.ϖ : F) = 1)
    (z : X) (hz : z (ofAdd 1) = M.χ M.tC) (p : W) :
    average M U z p 1 = (permute z Fin.revPerm (ofAdd (shift m)) : ℂ) * value q (coord z) p 1 := by
  have he : IntegralReduction.integralPerm (ValuativeRel.valuation F) (1 : W) = 1 :=
    Subtype.ext (map_one (permutation _ _))
  have hc : permute z p (ofAdd 1) = M.χ M.tC := hz
  unfold average
  simp only [permAverage, he, M.congruenceAverage_one_mul_modulus ho _ _ hc]
  rw [weight_sum, mask_eq q, value]
  split_ifs with h
  · have hp : p = Fin.revPerm := by
      apply Equiv.ext
      intro i
      simpa using congrArg Fin.rev (DFunLike.congr_fun h i).symm
    rw [hp]
  · simp

variable [∀ b, (U b).Normal] (hU : ∀ b, U b ≤ M.cartanStabilizer b) (hM : M.HasSphericalRecursion)

private theorem rearrange {d a b x y t : ℂ} (hq : d ≠ 0) (hb : b ≠ 0)
    (h : d⁻¹ * (1 - a / b) * x + (1 - d⁻¹) * y = (1 - d⁻¹ * (a / b)) * t) :
    (b - a) * x = (d * b - a) * t - (d - 1) * b * y := by
  field_simp at h
  linear_combination h

include hU hM in
private theorem average_step (z : X) (hz : z (ofAdd 1) = M.χ M.tC) (p w : W)
    {i j : Fin (m+1)} (hij : i.val + 1 = j.val) (hd : w⁻¹ j < w⁻¹ i) :
    (coord z (p j) - coord z (p i)) * average M U z p w =
      (q * coord z (p j) - coord z (p i)) *
        average M U z (p * simpleReflection i j) (simpleReflection i j * w) -
      (q - 1) * coord z (p j) * average M U z p (simpleReflection i j * w) := by
  let u := simpleReflection i j * w
  have hu : u⁻¹ i < u⁻¹ j := by simpa [u, simpleReflection] using hd
  have hs : simpleReflection i j * u = w := by simp [u, simpleReflection]
  have hc : permute z p (ofAdd 1) = M.χ M.tC := hz
  have hq : q ≠ 0 := by
    have hp : (0 : ℝ) < LocalField.residueCardinality F := IwasawaCartan.residueCardinality_pos
    exact_mod_cast (show LocalField.residueCardinality F ≠ 0 by exact_mod_cast hp.ne')
  unfold average
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have he := hM (weight s) (U _) (hU _) i j hij u hu _ hc
  rw [hs, root_coord, coord_permute, coord_permute, ← permute_swap] at he
  rw [mul_left_comm, rearrange hq (coord_ne_zero z (p j)) he]
  unfold u
  ring

private def target (d : ℂ) (z : X) (p w : W) : ℂ :=
  (permute z Fin.revPerm (ofAdd (shift m)) : ℂ) * value d (coord z) p w

private theorem continuous_target (d : ℂ) (z : X) (p w : W) (i j : Fin (m+1)) :
    Continuous (fun t : ℝ => target d (z * rootPerturb i j t) p w) := by
  unfold target
  apply Continuous.mul
  · simp only [permute, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.mul_apply, Units.val_mul,
      rootPerturb, Units.val_mk0]
    fun_prop
  unfold value
  by_cases h : w⁻¹ = Fin.revPerm * p
  · simp only [h, ↓reduceIte, product]
    apply continuous_finsetProd
    intro x _
    split_ifs
    · exact (continuous_const.mul (coord_continuous z i j x.2)).sub (coord_continuous z i j x.1)
    · exact (coord_continuous z i j x.2).sub (coord_continuous z i j x.1)
  simp only [h, ↓reduceIte]
  exact continuous_const

omit [∀ b, (U b).Normal] in
private theorem extend_eq (z : X) (hz : z (ofAdd 1) = M.χ M.tC) (p w : W)
    {i j : Fin (m+1)} (hne : i ≠ j)
    (h : ∀ a : X, a (ofAdd 1) = M.χ M.tC → coord a (p j) ≠ coord a (p i) →
      average M U a p w = target q a p w) :
    average M U z p w = target q z p w := by
  by_cases he : coord z (p j) = coord z (p i)
  · have hx : z (latticeRoot (p i) (p j)) = 1 := by
      apply Units.ext
      rw [root_coord, he, div_self (coord_ne_zero _ _), Units.val_one]
    have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        average M U (z * rootPerturb (p i) (p j) t) p w =
          target q (z * rootPerturb (p i) (p j) t) p w := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply h
      · rw [MonoidHom.mul_apply, rootPerturb_scalar, mul_one, hz]
      · intro he'
        have hr : (z * rootPerturb (p i) (p j) t) (latticeRoot (p i) (p j)) = 1 := by
          apply Units.ext
          rw [root_coord, he', div_self (coord_ne_zero _ _), Units.val_one]
        rw [MonoidHom.mul_apply, hx, one_mul] at hr
        exact rootPerturb_ne (p.injective.ne hne) ht hr
    have hl := tendsto_nhds_unique_of_eventuallyEq
      ((continuous_average M U z p w i j).continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
      ((continuous_target q z p w (p i) (p j)).continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto ht
    have heq : z * rootPerturb (p i) (p j) 0 = z := by
      ext b
      simp [MonoidHom.mul_apply, rootPerturb_zero]
    rw [heq] at hl
    exact hl
  exact h z hz he

include hU hM in
private theorem average_formula (ho : FML.ord F (M.ϖ : F) = 1)
    (w p : W) (hb : L w⁻¹ ≤ L (Fin.revPerm * p)) (z : X) (hz : z (ofAdd 1) = M.χ M.tC) :
    average M U z p w = target q z p w := by
  by_cases hw : w = 1
  · subst w
    exact average_one M U ho z hz p
  obtain ⟨i, j, hij, hd⟩ := PositiveSpherical.exists_descent (inv_ne_one.mpr hw)
  let u := simpleReflection i j * w
  have hlt : L u⁻¹ < L w⁻¹ := by
    have hu : u⁻¹ = w⁻¹ * simpleReflection i j := by
      unfold u
      rw [mul_inv_rev, simpleReflection, Equiv.swap_inv]
    rw [hu, ← permutationInversionCount_mul_simpleReflection hij hd]
    exact Nat.lt_succ_self _
  apply extend_eq M U z hz p w (i := i) (j := j) (by omega)
  intro a ha hne
  have h₁ := average_formula ho u p (hlt.le.trans hb) a ha
  have h₂ := average_formula ho u (p * simpleReflection i j) (shorter_bound hij hb hlt) a ha
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [average_step M U hU hM a ha p w hij hd, h₁, h₂]
  unfold target u
  rw [mul_left_comm (coord a (p j) - coord a (p i)), value_step q (coord a) p w hij hd hb]
  ring
termination_by permutationInversionCount (m+1) w⁻¹

include hU hM in
/-- On permutation representatives the weighted sum vanishes off the longest element.
The simple-reflection calculation holds even at singular parameters. -/
theorem average_eq (ho : FML.ord F (M.ϖ : F) = 1)
    (z : X) (hz : z (ofAdd 1) = M.χ M.tC) (w : W) :
    average M U z 1 w = if w = Fin.revPerm then
      (permute z Fin.revPerm (ofAdd (shift m)) : ℂ) *
        ∏ x ∈ pairs (m+1), (q * coord z x.2 - coord z x.1) else 0 := by
  have he : w⁻¹ = Fin.revPerm ↔ w = Fin.revPerm := by
    rw [inv_eq_iff_eq_inv]
    rfl
  rw [average_formula M U hU hM ho w 1 (by rw [mul_one]; exact length_le_rev _) z hz,
    target, value, mul_one]
  simp only [he]
  split_ifs
  · congr 1
    apply Finset.prod_congr rfl
    intro x hx
    simp [mem_pairs.mp hx]
  · exact mul_zero _

include hU hM in
theorem average_rev_ne_zero (ho : FML.ord F (M.ϖ : F) = 1)
    (z : X) (hz : z (ofAdd 1) = M.χ M.tC) (hord : Monotone fun i => ‖coord z i‖) :
    average M U z 1 Fin.revPerm ≠ 0 := by
  rw [average_eq M U hU hM ho z hz, ite_eq_left rfl]
  refine mul_ne_zero (Units.ne_zero _) (Finset.prod_ne_zero_iff.mpr ?_)
  intro x hx
  apply sub_ne_zero.mpr
  intro he
  have hq : 1 < ‖q‖ := by
    rw [Complex.norm_natCast]
    exact_mod_cast LocalField.residueCardinality_gt_one F
  have hlt := lt_mul_of_one_lt_left (norm_pos_iff.mpr (coord_ne_zero z x.2)) hq
  rw [← norm_mul, he] at hlt
  exact (hord (mem_pairs.mp hx).le).not_gt hlt

end Langlands.KazhdanPatterson.Longest
