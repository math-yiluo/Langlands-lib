import Langlands.Endoscopy.Classical.EvenOrthogonalStatement
import Mathlib.FieldTheory.Galois.Infinite

/-! # The component action on the complex even orthogonal dual -/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal

variable {m : ℕ}

private theorem det_of_axes (a : Space m ℂ ≃ₗ[ℂ] Space m ℂ) (f : Index m → ℂ)
    (h : ∀ i, a (Pi.single i 1) = f i • Pi.single i 1) :
    (LinearEquiv.det a).val = ∏ i, f i := by
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix', ← Matrix.det_diagonal]
  congr 1
  ext i j
  rw [LinearMap.toMatrix'_apply, LinearEquiv.coe_coe, h]
  by_cases hij : i = j <;> simp [hij]

private theorem det_reflection (m : ℕ) : det m (1 : ℂˣ) (epsilon m 1) = -1 := by
  apply Units.ext
  change (LinearEquiv.det (reflect m ℂ)).val = -1
  rw [det_of_axes _ (fun i => if i = .inr none then -1 else 1)]
  · simp
  · intro i
    funext j
    by_cases h : j = i <;> simp [reflect, h]

/-- From hyperbolic coordinates to the coordinates of `pairing`. -/
private def fromSplit (m : ℕ) : Space m ℂ ≃ₗ[ℂ] Space m ℂ where
  toFun v i := match i with
    | .inl none => (v (.inl none) + v (.inr none)) / 2
    | .inr none => (v (.inl none) - v (.inr none)) / 2
    | _ => v i
  invFun v i := match i with
    | .inl none => v (.inl none) + v (.inr none)
    | .inr none => v (.inl none) - v (.inr none)
    | _ => v i
  left_inv v := by funext i; rcases i with (_ | _) | (_ | _) <;> dsimp <;> ring
  right_inv v := by funext i; rcases i with (_ | _) | (_ | _) <;> dsimp <;> ring
  map_add' v w := by funext i; rcases i with (_ | _) | (_ | _) <;> simp <;> ring
  map_smul' a v := by funext i; rcases i with (_ | _) | (_ | _) <;> simp <;> ring

private def splitPair (v w : Space m ℂ) : ℂ :=
  ∑ i : Half m, (v (.inl i) * w (.inr i) + v (.inr i) * w (.inl i))

private theorem pair_split (v w : Space m ℂ) :
    form m (1 : ℂˣ) (fromSplit m v) (fromSplit m w) = splitPair v w := by
  change pairing m (1 : ℂˣ) _ _ = _
  simp [pairing, fromSplit, splitPair, Half, Fintype.sum_option]
  ring

private theorem det_split (a : Space m ℂ ≃ₗ[ℂ] Space m ℂ) (f : Index m → ℂ)
    (h : ∀ i, a (Pi.single i 1) = f i • Pi.single i 1)
    (hp : ∀ i : Half m, f (.inl i) * f (.inr i) = 1) : LinearEquiv.det a = 1 := by
  apply Units.ext
  rw [det_of_axes a f h, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  simp [hp]

/-- A single hyperbolic plane is dilated by 2 on one axis and by 1/2 on the other. -/
private def weight (k : Half m) : Index m → ℂ
  | .inl i => if i = k then 2 else 1
  | .inr i => if i = k then 2⁻¹ else 1

private theorem weight_pair (k i : Half m) : weight k (.inl i) * weight k (.inr i) = 1 := by
  by_cases h : i = k <;> norm_num [weight, h]

private theorem separates {i j : Index m} (hne : i ≠ j) :
    ∃ k : Half m, weight k i ≠ weight k j := by
  cases i with
  | inl i =>
    use i
    cases j with
    | inl j => simp at hne; norm_num [weight, Ne.symm hne]
    | inr j => by_cases h : j = i <;> norm_num [weight, h]
  | inr i =>
    use i
    cases j with
    | inl j => by_cases h : j = i <;> norm_num [weight, h]
    | inr j => simp at hne; norm_num [weight, Ne.symm hne]

private def dilation (k : Half m) : Space m ℂ ≃ₗ[ℂ] Space m ℂ where
  toFun v i := weight k i * v i
  invFun v i := (weight k i)⁻¹ * v i
  left_inv v := by
    funext i
    apply inv_mul_cancel_left₀
    cases i with
    | inl i | inr i => by_cases h : i = k <;> norm_num [weight, h]
  right_inv v := by
    funext i
    apply mul_inv_cancel_left₀
    cases i with
    | inl i | inr i => by_cases h : i = k <;> norm_num [weight, h]
  map_add' v w := by funext i; simp [mul_add]
  map_smul' a v := by funext i; simp [mul_left_comm]

private theorem dilation_axis (k : Half m) (i : Index m) :
    dilation k (Pi.single i 1) = weight k i • Pi.single i 1 := by
  funext j
  by_cases h : j = i <;> simp [dilation, h]

private theorem dilation_pair (k : Half m) (v w : Space m ℂ) :
    splitPair (dilation k v) (dilation k w) = splitPair v w := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [dilation, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_mul_mul_comm, weight_pair, one_mul,
    mul_mul_mul_comm (weight k (.inr i)), mul_comm (weight k (.inr i)), weight_pair, one_mul]

private def torusElt (k : Half m) : dual m :=
  ⟨⟨((fromSplit m).symm.trans (dilation k)).trans (fromSplit m), by
    intro v w
    obtain ⟨v, rfl⟩ := (fromSplit m).surjective v
    obtain ⟨w, rfl⟩ := (fromSplit m).surjective w
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, pair_split, dilation_pair]⟩,
   by
    change LinearEquiv.det (((fromSplit m).symm.trans (dilation k)).trans (fromSplit m)) = 1
    rw [LinearEquiv.det_conj]
    exact det_split _ _ (dilation_axis k) (weight_pair k)⟩

private theorem det_commuting (a : Space m ℂ ≃ₗ[ℂ] Space m ℂ)
    (hp : ∀ v w, splitPair (a v) (a w) = splitPair v w)
    (hc : ∀ k v, a (dilation k v) = dilation k (a v)) : LinearEquiv.det a = 1 := by
  let f : Index m → ℂ := fun i => a (Pi.single i 1) i
  have h (i : Index m) : a (Pi.single i 1) = f i • Pi.single i 1 := by
    funext j
    by_cases hij : i = j
    · subst j; simp [f]
    obtain ⟨k, hk⟩ := separates hij
    have e := hc k (Pi.single i 1)
    rw [dilation_axis, map_smul] at e
    have eq : weight k i * a (Pi.single i 1) j = weight k j * a (Pi.single i 1) j := congrFun e j
    have hz := (mul_eq_mul_right_iff.mp eq).resolve_left hk
    simp [hz, Ne.symm hij]
  apply det_split a f h
  intro i
  have e := hp (Pi.single (.inl i) 1) (Pi.single (.inr i) 1)
  rw [h, h] at e
  simpa [splitPair, Pi.single_apply] using e

private theorem det_centralizer (a : full m (1 : ℂˣ))
    (hc : ∀ g : dual m, a * g.val = g.val * a) : det m 1 a = 1 := by
  change LinearEquiv.det a.val = 1
  rw [← LinearEquiv.det_conj a.val (fromSplit m).symm]
  apply det_commuting
  · intro v w
    rw [← pair_split, ← pair_split]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
    exact a.property _ _
  · intro k v
    have h : a.val ((torusElt k).val.val (fromSplit m v)) =
        (torusElt k).val.val (a.val (fromSplit m v)) :=
      congrArg (fun b : full m (1 : ℂˣ) => b.val (fromSplit m v)) (hc (torusElt k))
    simpa only [torusElt, LinearEquiv.trans_apply, LinearEquiv.symm_symm,
      LinearEquiv.symm_apply_apply] using congrArg (fromSplit m).symm h

private theorem dual_outer (g : dual m) : dualAction m (-1) ≠ MulAut.conj g := by
  intro he
  have hc (x : dual m) : g.val⁻¹ * epsilon m 1 * x.val = x.val * (g.val⁻¹ * epsilon m 1) := by
    have h : component m (1 : ℂˣ) (-1) * x.val * (component m 1 (-1))⁻¹ =
        g.val * x.val * g.val⁻¹ := congrArg Subtype.val (DFunLike.congr_fun he x)
    simp [component] at h
    rw [mul_inv_eq_iff_eq_mul] at h
    rw [mul_assoc, h, mul_assoc g.val, mul_assoc g.val, inv_mul_cancel_left, mul_assoc]
  have e := det_centralizer _ hc
  have hg : det m 1 g.val = 1 := g.property
  rw [map_mul, map_inv, hg, inv_one, one_mul, det_reflection] at e
  have h := congrArg Units.val e
  norm_num at h

private theorem standard_det {Γ : Type*} [Group Γ] (χ : Γ →* ℤˣ)
    (z : dual m ⋊[twist m χ] Γ) :
    (det m (1 : ℂˣ) (standard m χ z)).val = ((χ z.right : ℤ) : ℂ) := by
  have h : det m (1 : ℂˣ) z.left.val = 1 := z.left.property
  change (det m (1 : ℂˣ) (z.left.val * component m 1 (χ z.right))).val = _
  rw [map_mul, h, one_mul]
  rcases Int.units_eq_one_or (χ z.right) with hs | hs <;> simp [hs, component, det_reflection]

/-- The component involution is outer, and its Galois pullback is detected by the discriminant. -/
theorem dualStatement : DualStatement := by
  intro m
  refine ⟨by rw [← map_pow]; simp, dual_outer, ?_⟩
  intro F _ _ d K _ _ _ r hr
  classical
  have hfix (σ : K ≃ₐ[F] K) (hs : σ r = r) : galoisAction m d r hr σ = 1 := by
    change dualAction m (discrSign d r hr σ) = 1
    simp [discrSign, hs]
  have hmove (σ : K ≃ₐ[F] K) (hs : σ r ≠ r) : galoisAction m d r hr σ = dualAction m (-1) := by
    change dualAction m (discrSign d r hr σ) = _
    simp [discrSign, hs]
  refine ⟨⟨?_, ?_⟩, fun σ => ⟨hfix σ, ?_⟩, standard_det (discrSign d r hr)⟩
  · intro h
    have hfixed (σ : K ≃ₐ[F] K) : σ r = r := by
      by_contra hs
      apply dual_outer (1 : dual m)
      rw [← hmove σ hs, h, map_one]
      rfl
    obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed r).mpr hfixed
    refine ⟨x, (algebraMap F K).injective ?_⟩
    rw [map_mul, hx, ← sq, hr]
  · rintro ⟨x, hx⟩
    have hsq : r ^ 2 = (algebraMap F K x) ^ 2 := by rw [hr, hx, map_mul, sq]
    apply MonoidHom.ext
    intro σ
    apply hfix
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with e | e <;> rw [e] <;> simp
  · intro hs
    apply hmove
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    have hne : r ≠ 0 := by
      intro h
      rw [h, zero_pow (by decide : 2 ≠ 0)] at hr
      exact ((map_ne_zero (algebraMap F K)).mpr d.ne_zero) hr.symm
    rw [hs]
    exact neg_ne_self.mpr hne

end Langlands.Endoscopy.EvenOrthogonal
