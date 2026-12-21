import Langlands.Endoscopy.Classical.TitsEvenGeometryProof
import Langlands.Endoscopy.Classical.TitsPinningProof
import Langlands.Endoscopy.Classical.TitsProductProof

/-! # Rational transporters of standard Levi subgroups in even special orthogonal groups -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalTits.Even

universe u v

namespace Classification

open Coroot

variable {n : ℕ} {L M : Levi .even n} {x : Lattice n}

private theorem valid (a : Signed n) : a.valid .even := by simp [Signed.valid]

private theorem positive_identity (w : Signed n) (hw : Even w.flips.card)
    (hp : ∀ r ∈ positive .even n, w.act r ∈ positive .even n) : w = Signed.identity n := by
  apply Pinning.sorted w (k := .even) ⟨valid w, fun _ => Nat.even_iff.mp hw⟩
  intro s
  cases s with
  | adjacent i j h =>
    have hij : i < j := by omega
    have ht := height_pos (hp (axis i - axis j) (positive_iff.mpr (.inl ⟨i,j,hij,rfl⟩)))
    rw [map_sub, act_axis, act_axis] at ht
    cases hi : w.flip i <;> cases hj : w.flip j <;>
      simp [Pinning.ascent, Pinning.code, axis, sub_dotProduct, hi, hj] at ht ⊢ <;> omega
  | terminal _ _ h => simp at h
  | fork i j h _ _ =>
    have hij : i < j := by omega
    have ht := height_pos (hp (axis i + axis j)
      (positive_iff.mpr (.inr (.inl ⟨by decide,i,j,hij,rfl⟩))))
    rw [map_add, act_axis, act_axis] at ht
    cases hi : w.flip i <;> cases hj : w.flip j <;>
      simp [Pinning.ascent, Pinning.code, Pinning.toggle, axis, add_dotProduct, hi, hj,
        hij.ne] at ht ⊢ <;> omega

private theorem unique_action (hs : L.Standard) {a b : Signed n}
    (ha : L.pos.image a.act = M.pos) (hb : L.pos.image b.act = M.pos)
    (he : a.act L.level = b.act L.level)
    (hp : (a.flips.card : ZMod 2) = b.flips.card) : a = b := by
  let w := b.inverse.comp a
  have hw : Even w.flips.card := by
    have ht : b.inverse.comp b = Signed.identity n := by ext i <;> simp [Signed.comp,
      Signed.inverse, Signed.identity]
    rw [← ZMod.natCast_eq_zero_iff_even, show w = _ from rfl, flips_comp_parity, hp,
      ← flips_comp_parity, ht]
    simp [Signed.flips, Signed.identity]
  have hfix : w.act L.level = L.level := by rw [act_comp, he, Signed.inverse_act_act]
  have hid : w = Signed.identity n := by
    apply positive_identity w hw
    intro r hr
    by_cases hz : dotProduct r L.level = 0
    · have hm : a.act r ∈ L.pos.image b.act := by
        rw [hb, ← ha]
        exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hr,hz⟩)
      obtain ⟨z,hz',ez⟩ := Finset.mem_image.mp hm
      rw [act_comp, ← ez, Signed.inverse_act_act]
      exact (Finset.mem_filter.mp hz').1
    · rcases act_sign (valid w) hr with h | h
      · exact h
      have ht := hs.1 _ h
      rw [neg_dotProduct, ← hfix, Signed.dotProduct_act] at ht
      have := hs.1 _ hr
      omega
  have H : b.comp w = a := by ext i <;> simp [w, Signed.comp, Signed.inverse]
  rw [← H, hid]
  ext i <;> simp [Signed.comp, Signed.identity]

private theorem positive_action (ha : ∃ a : Signed n, a.act L.level = x) :
    ∃ a : Signed n, a.act L.level = x ∧ ∀ r ∈ L.pos, a.act r ∈ positive .even n := by
  classical
  let : Finite (Signed n) := Finite.of_injective (fun a => (a.perm, a.flip))
    (by rintro ⟨_,_⟩ ⟨_,_⟩ h; simpa using h)
  let := Fintype.ofFinite (Signed n)
  let ρ : Lattice n := fun i => (n : ℤ) - i.val
  let S := Finset.univ.filter (fun a : Signed n => a.act L.level = x)
  have hS : S.Nonempty := by simpa [S, Finset.Nonempty] using ha
  obtain ⟨a,hax,hmax⟩ := S.exists_max_image (fun a => dotProduct (a.act ρ) ρ) hS
  have ha' := (Finset.mem_filter.mp hax).2
  refine ⟨a,ha',fun r hr => ?_⟩
  obtain ⟨hp,hzero⟩ := Finset.mem_filter.mp hr
  rcases act_sign (valid a) hp with h | h
  · exact h
  have hneg := height_pos h
  rw [neg_dotProduct] at hneg
  have hnorm : dotProduct r r = 2 := by
    rcases positive_iff.mp hp with ⟨i,j,hij,rfl⟩ | ⟨_,i,j,hij,rfl⟩ | ⟨h,_⟩ | ⟨h,_⟩
    · simp [axis, hij.ne, hij.ne']
    · simp [axis, hij.ne, hij.ne']
    · contradiction
    · contradiction
  obtain ⟨f,_,hf⟩ := reflection hp
  obtain ⟨c,hc,ec⟩ := hf L.level
  rw [hnorm, hzero] at ec
  rw [show c = 0 by omega, zero_smul, sub_eq_zero] at hc
  have hb : a.comp f ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    rw [act_comp, ← hc, ha']⟩
  have hm := hmax _ hb
  rw [act_comp] at hm
  obtain ⟨u,hu,eu⟩ := hf ρ
  rw [hnorm] at eu
  have hu' : 0 < u := by have hρ : 0 < dotProduct r ρ := height_pos hp; omega
  have hh := congrArg (fun z => dotProduct (a.act z) ρ) hu
  rw [map_sub, map_zsmul, sub_dotProduct, smul_dotProduct, zsmul_eq_mul, Int.cast_id] at hh
  have hl : dotProduct (a.act r) ρ < 0 := neg_pos.mp hneg
  exact False.elim ((not_lt_of_ge (sub_nonneg.mpr hm)) (hh.trans_lt (mul_neg_of_pos_of_neg hu' hl)))

private theorem pos_le {a : Signed n} (hc : a.act L.level ∈ M.splitCenter)
    (ha : ∀ r ∈ L.pos, a.act r ∈ positive .even n) : M.pos ⊆ L.pos.image a.act := by
  intro r hr
  obtain ⟨hp,_⟩ := Finset.mem_filter.mp hr
  have hz := hc.2 r hr
  rw [← a.act_inverse_act r, Signed.dotProduct_act] at hz
  rcases act_sign (valid a.inverse) hp with h | h
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨h,hz⟩, a.act_inverse_act r⟩
  have hn := ha _ (Finset.mem_filter.mpr ⟨h,by rw [neg_dotProduct,hz,neg_zero]⟩)
  rw [map_neg, Signed.act_inverse_act] at hn
  exact (neg_not_pos hp hn).elim

private theorem gal_pos (h : L.Standard) : L.pos.image L.galois.act = L.pos := by
  ext r
  have he := h.2.1
  constructor
  · rintro hr
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hp,hz⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨he ▸ Finset.mem_image_of_mem _ hp, by
      rw [← h.2.2, Signed.dotProduct_act, hz]⟩
  · intro hr
    obtain ⟨hp,hz⟩ := Finset.mem_filter.mp hr
    rw [← he] at hp
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hp
    rw [← h.2.2, Signed.dotProduct_act] at hz
    exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hu,hz⟩, rfl⟩

private theorem relative_of_pos (hs : L.Standard) (ht : M.Standard)
    (hgal : L.galois = M.galois) {a : Signed n}
    (hc : a.act L.level ∈ M.splitCenter) (ha : L.pos.image a.act = M.pos) : L.Relative M a := by
  refine ⟨valid _, fun x => ?_,ha⟩
  rw [← act_comp, ← act_comp]
  suffices a.comp L.galois = M.galois.comp a by rw [this]
  apply unique_action hs (M := M)
  · rw [show (a.comp L.galois).act = a.act.comp L.galois.act by
      apply AddMonoidHom.ext; intro x; exact act_comp _ _ x]
    change L.pos.image (a.act ∘ L.galois.act) = M.pos
    rw [← Finset.image_image, gal_pos hs, ha]
  · rw [show (M.galois.comp a).act = M.galois.act.comp a.act by
      apply AddMonoidHom.ext; intro x; exact act_comp _ _ x]
    change L.pos.image (M.galois.act ∘ a.act) = M.pos
    rw [← Finset.image_image, ha, gal_pos ht]
  · rw [act_comp, act_comp, hs.2.2, hc.1]
  · rw [flips_comp_parity, flips_comp_parity, hgal, add_comm]

private abbrev I (n : ℕ) := Coord .even n
private abbrev P (a : Signed n) := Geometry.perm a

private theorem exp_rev (x : Lattice n) (i : I n) :
    exponent .even x i.rev = -exponent .even x i := BC.Transporter.exp_rev (b := .sp) x i

private theorem exp_perm (a : Signed n) (x : Lattice n) (i : I n) :
    exponent .even (a.act x) (P a i) = exponent .even x i := by
  have h : exponent .even (a.act x) (P a i) = exponent .even (a.inverse.act (a.act x)) i :=
    BC.Transporter.exp_row (b := .sp) a _ i
  rw [h, Signed.inverse_act_act]

private theorem signed_transversal (x : Lattice n) (f : I n → ℤ)
    (hf : ∀ i, f i.rev = -f i) (σ : Equiv.Perm (I n))
    (hs : ∀ i, f (σ i) = exponent .even x i) : ∃ a : Signed n, exponent .even (a.act x) = f := by
  obtain ⟨τ,ho,ht⟩ := BC.Transporter.sort (exponent .even x) f σ (by intros; rw [hs,hs])
  have hp (i : I n) : f (τ i) = exponent .even x i := (ht i).trans (hs i)
  have hrev := BC.Transporter.ordered_rev (exp_rev x) hf ho (by intros; rw [hp,hp])
    (by intro i; rw [hp,hp,exp_rev])
  obtain ⟨a,ha⟩ := BC.Transporter.signed_of_rev (b := .sp) (n := n) τ hrev
  refine ⟨a,?_⟩
  funext i
  obtain ⟨i,rfl⟩ := (P a).surjective i
  rw [exp_perm, show P a i = τ i from ha i, hp]

section Matrix
variable {K : Type*} [Field K] {X : Matrix (I n) (I n) K}

private def Isometry (X : Matrix (I n) (I n) K) : Prop :=
  ∀ i j, ∑ k, X k.rev i * X k j = if i = j.rev then 1 else 0

private def Matches (X : Matrix (I n) (I n) K) (x y : Lattice n) : Prop :=
  ∀ i j, X i j ≠ 0 → exponent .even y i = exponent .even x j

/-- On nonzero levels, the two opposite halves of the isometry have inverse determinants. -/
private theorem det_blocks (ho : Isometry X) (hx : ∀ i, exponent .even x i ≠ 0)
    (h : Matches X x x) : X.det = 1 := by
  let p (i : I n) := 0 < exponent .even x i
  have hz (i) (hi : ¬p i) (j) (hj : p j) : X i j = 0 := by
    by_contra he
    exact hi (by unfold p; rw [h i j he]; exact hj)
  let e : Subtype p ≃ {i // ¬p i} :=
    { toFun i := ⟨i.val.rev, by
        have hi := i.property; unfold p at *; rw [exp_rev]; omega⟩
      invFun i := ⟨i.val.rev, by
        have hi := i.property; have := hx i.val; unfold p at *; rw [exp_rev]; omega⟩
      left_inv i := Subtype.ext (Fin.rev_rev _)
      right_inv i := Subtype.ext (Fin.rev_rev _) }
  let A := X.toSquareBlockProp p
  let B := (X.toSquareBlockProp fun i => ¬p i).submatrix e e
  have hprod : B.transpose * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change (∑ k : Subtype p, X k.val.rev i.val.rev * X k.val j.val) = _
    let f (k : I n) := X k.rev i.val.rev * X k j.val
    calc
      _ = ∑ k ∈ Finset.univ.filter p, f k :=
        (Finset.sum_subtype (p := p) _ (by simp) f).symm
      _ = ∑ k, f k := Finset.sum_subset (Finset.filter_subset _ _) (by
        intro k hk hn
        rw [Finset.mem_filter] at hn
        simp [f, hz k (fun h => hn ⟨hk,h⟩) j j.property])
      _ = _ := by
        unfold f
        rw [ho i.val.rev j.val]
        simp [Subtype.val_inj]
  have hd := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_one, Matrix.det_transpose] at hd
  unfold B A at hd
  rw [Matrix.det_submatrix_equiv_self] at hd
  rw [Matrix.twoBlockTriangular_det X p hz, mul_comm, hd]

private theorem parity [CharZero K] (ho : Isometry X) (hd : X.det = 1) (a : Signed n)
    (h : Matches X x (a.act x)) (hx : ∀ i, exponent .even x i ≠ 0) : Even a.flips.card := by
  have h' : Isometry (X.submatrix (P a) id) := by
    intro i j
    simp only [Matrix.submatrix_apply, id, Geometry.perm_rev]
    exact (Equiv.sum_comp (P a) (fun k => X k.rev i * X k j)).trans (ho i j)
  have hb := det_blocks h' hx (by
    intro i j hij
    rw [← exp_perm a x i, h _ _ hij]; rfl)
  rw [Matrix.det_permute, hd, mul_one, Geometry.sign_perm] at hb
  apply (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : K) ≠ 1)).mp
  simpa using hb

private theorem ne_rev (i : I n) : i ≠ i.rev := by
  intro e
  have h := congrArg Fin.val e
  rw [Fin.val_rev] at h
  have : i.val < 2 * n := i.isLt
  simp only [Kind.dim] at h
  omega

/-- Each pair of opposite weight lines is a hyperbolic plane. An isometry preserving
all these planes acts diagonally on the lines after squaring. -/
private theorem diagonal_sq [CharZero K] (ho : Isometry X)
    (hb : ∀ i j, i ≠ j → i ≠ j.rev → X i j = 0) :
    ∃ f, X * X = Matrix.diagonal f := by
  have pair (i j : I n) : X j.rev i * X j j + X j i * X j.rev j =
      if i = j.rev then 1 else 0 := by
    have h := ho i j
    rw [Finset.sum_eq_add_of_mem j j.rev (Finset.mem_univ _) (Finset.mem_univ _)
      (ne_rev j) (fun k _ hk => by rw [hb k j hk.1 hk.2, mul_zero]), Fin.rev_rev] at h
    exact h
  have vanish (j : I n) (hn : X j.rev j ≠ 0) : X j j = 0 := by
    have h := pair j j
    rw [ite_eq_right (ne_rev j), mul_comm (X j j), ← two_mul] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left two_ne_zero)).resolve_left hn
  refine ⟨fun i => (X * X) i i,?_⟩
  ext i j
  by_cases he : i = j
  · subst i; rw [Matrix.diagonal_apply_eq]
  rw [Matrix.diagonal_apply_ne _ he, Matrix.mul_apply,
    Finset.sum_eq_add_of_mem j j.rev (Finset.mem_univ _) (Finset.mem_univ _)
      (ne_rev j) (fun k _ hk => by rw [hb k j hk.1 hk.2, mul_zero])]
  by_cases he' : i = j.rev
  · subst i
    by_cases h : X j.rev j = 0
    · simp [h]
    have h' : X j.rev.rev j.rev ≠ 0 := by
      rw [Fin.rev_rev]
      intro hz
      have hh := pair j.rev j
      simp [vanish j h,hz] at hh
    simp [vanish j h, vanish j.rev h']
  · have h : i ≠ j.rev.rev := by simpa
    simp [hb i j he he', hb i j.rev he' h]

private theorem transversal (hd : X.det = 1) : ∃ σ : Equiv.Perm (I n), ∀ i, X (σ i) i ≠ 0 := by
  have hdet : X.det ≠ 0 := hd ▸ one_ne_zero
  rw [Matrix.det_apply'] at hdet
  obtain ⟨σ, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  refine ⟨σ, fun i hi => hp ?_⟩
  apply mul_eq_zero_of_right
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

private theorem intertwine {s t : I n → K}
    (h : X * Matrix.diagonal s = Matrix.diagonal t * X) {i j : I n} (he : X i j ≠ 0) :
    s j = t i := by
  have hh := congrArg (fun Y : Matrix (I n) (I n) K => Y i j) h
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at hh
  exact mul_right_cancel₀ he hh

private theorem exp_add (x : Lattice n) (j : I n) :
    exponent .even (x + x) j = exponent .even x j + exponent .even x j := by
  unfold exponent
  split_ifs <;> simp

/-- Reading the doubled weights along a nonvanishing transversal gives an integral
matching of the original weights, compatible with opposition. -/
private theorem match_of_diagonal [CharZero K] {t : I n → K} (hd : X.det = 1)
    (ho : Isometry (Matrix.diagonal t))
    (h : X * torus .even K (x + x) (Geometry.two K) = Matrix.diagonal t * X) :
    ∃ a : Signed n, Matches X x (a.act x) := by
  obtain ⟨σ,hσ⟩ := transversal hd
  let f (i : I n) := exponent .even x (σ.symm i)
  have he (i j : I n) (hij : X i j ≠ 0) :
      (2 : K) ^ (exponent .even x j + exponent .even x j) = t i := by
    rw [← exp_add]
    exact intertwine h hij
  have hf (i : I n) : (2 : K) ^ (f i + f i) = t i := he i _ (by simpa using hσ (σ.symm i))
  have hrev (i : I n) : f i.rev = -f i := by
    have hp := ho i.rev i
    rw [Fintype.sum_eq_single i (fun j hj => by rw [Matrix.diagonal_apply_ne _ hj, mul_zero]),
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ite_eq_left rfl, ← hf, ← hf,
      ← zpow_add₀ two_ne_zero, ← zpow_zero (2 : K)] at hp
    have := Geometry.two_inj hp
    omega
  obtain ⟨a,ha⟩ := signed_transversal x f hrev σ (by intro i; simp [f])
  refine ⟨a, fun i j hij => ?_⟩
  rw [ha]
  have := Geometry.two_inj ((hf i).trans (he i j hij).symm)
  omega

private theorem diag_of_match {y : Lattice n} (hd : X.det = 1) (hm : Matches X x y)
    (u : Kˣ) {t : I n → K}
    (h : X * torus .even K (x + x) u = Matrix.diagonal t * X) :
    Matrix.diagonal t = torus .even K (y + y) u := by
  obtain ⟨σ,hσ⟩ := transversal hd
  unfold torus
  congr 1
  funext i
  obtain ⟨j,rfl⟩ := σ.surjective i
  rw [exp_add, hm _ _ (hσ j), ← exp_add]
  exact (intertwine h (hσ j)).symm

end Matrix

private theorem center_half (h : x + x ∈ L.splitCenter) : x ∈ L.splitCenter := by
  refine ⟨?_,fun r hr => ?_⟩
  · have hh := h.1
    rw [map_add] at hh
    funext i
    have := congrFun hh i
    simp only [Pi.add_apply] at this
    omega
  · have hh := h.2 _ hr
    rw [dotProduct_add] at hh
    omega

private theorem last_zero {m : ℕ} {L : Levi .even (m + 1)} (hs : L.Standard)
    (hz : ¬∀ i, exponent .even L.level i ≠ 0) : L.level (Fin.last m) = 0 := by
  push Not at hz
  obtain ⟨i,hi⟩ := hz
  obtain ⟨j,hj⟩ : ∃ j, L.level j = 0 := by
    rcases Geometry.halves i with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact ⟨j, by rwa [exponent_left] at hi⟩
    · exact ⟨j, by rwa [exp_rev, exponent_left, neg_eq_zero] at hi⟩
  by_cases he : j = Fin.last m
  · exact he ▸ hj
  have hlt := lt_of_le_of_ne (Fin.le_last j) he
  have hd := hs.1 _ (positive_iff.mpr (.inl ⟨j,_,hlt,rfl⟩))
  have hp := hs.1 _ (positive_iff.mpr (.inr (.inl ⟨by decide,j,_,hlt,rfl⟩)))
  simp [axis, sub_dotProduct, add_dotProduct, hj] at hd hp
  omega

private theorem even_action {m : ℕ} {L : Levi .even (m + 1)} {K : Type*} [Field K] [CharZero K]
    {X : Matrix (I (m + 1)) (I (m + 1)) K} (ho : Isometry X) (hd : X.det = 1)
    (hs : L.Standard) (a : Signed (m + 1)) (hm : Matches X L.level (a.act L.level))
    (hp : ∀ r ∈ L.pos, a.act r ∈ positive .even (m + 1)) :
    ∃ b : Signed (m + 1), Even b.flips.card ∧ b.act L.level = a.act L.level ∧
      ∀ r ∈ L.pos, b.act r ∈ positive .even (m + 1) := by
  by_cases ha : Even a.flips.card
  · exact ⟨a,ha,rfl,hp⟩
  have hfix := (Geometry.swap_fix L.level).mpr (last_zero hs (mt (parity ho hd a hm) ha))
  refine ⟨a.comp (swapLast _), ?_, by rw [act_comp,hfix], fun r hr => ?_⟩
  · rw [Pinning.comp_last a (i := Fin.last m) rfl, Nat.even_iff, Pinning.parity_toggle]
    rw [Nat.even_iff] at ha
    omega
  · rw [act_comp]
    apply hp
    obtain ⟨h,hz⟩ := Finset.mem_filter.mp hr
    apply Finset.mem_filter.mpr
    constructor
    · rw [← Geometry.swap_positive]
      exact Finset.mem_image_of_mem _ h
    · rw [← hfix, Signed.dotProduct_act, hz]

open GenericIntertwining

section Transport
variable {G : Type*} [Group G] [TopologicalSpace G] {D E : Parabolic G}
  {K : Type*} [Field K] [CharZero K] {A : Frame .even n K G} {g : G}

private theorem carries_inv (hg : Frame.Carries D E g) : Frame.Carries E D g⁻¹ := by
  intro z
  simpa only [_root_.inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using
    (hg (g⁻¹ * z * g)).symm

private theorem conj_center (hg : Frame.Carries D E g) {U : Type*} [Monoid U]
    (c : U →* D.M) (hc : ∀ t, ∀ z : D.M, Commute (c t) z) :
    ∃ d : U →* E.M, (∀ t, (d t : G) = g * (c t : G) * g⁻¹) ∧ ∀ t, ∀ z : E.M, Commute (d t) z := by
  let d := ((MulAut.conj g).toMonoidHom.comp (D.M.subtype.comp c)).codRestrict E.M
    (fun t => (hg _).mp (c t).property)
  refine ⟨d, fun _ => rfl, fun t z => ?_⟩
  let w : D.M := ⟨g⁻¹ * z.val * g, by simpa using (carries_inv hg _).mp z.property⟩
  have h := congrArg (fun y : D.M => g * y.val * g⁻¹) (hc t w).eq
  apply Subtype.ext
  change (g * (c t : G) * g⁻¹) * z.val = z.val * (g * (c t : G) * g⁻¹)
  simp only [Subgroup.coe_mul, w] at h
  convert h using 1 <;> group

private def DiagSquare (A : Frame .even n K G) (E : Parabolic G) : Prop :=
  ∀ z : E.M, (∀ w : E.M, Commute z w) → ∃ f, A.read ((z : G) * z) = Matrix.diagonal f

/-- Transport the level, using the doubled cocharacter to obtain a diagonal action.
The matching recovers the original integral level before applying saturation. -/
private theorem match_center {F : Type*} [Field F] [CharZero F] [Algebra F K]
    (htop : A.connected = ⊤) (hr : A.Realizes L D F) (he : A.Exhausts M E F)
    (ho : ∀ z, Isometry (A.read z)) (hd : (A.read g).det = 1)
    (hs : DiagSquare A E) (hg : Frame.Carries D E g) :
    ∃ a : Signed n, Matches (A.read g) L.level (a.act L.level) ∧ a.act L.level ∈ M.splitCenter := by
  have hL : L.level ∈ L.splitCenter := ⟨hr.2.1.2.2,fun _ h => (Finset.mem_filter.mp h).2⟩
  obtain ⟨c,hc,hc',_⟩ := hr.2.2 ⟨_,hL⟩
  obtain ⟨d,hcgd,hcd⟩ := conj_center hg c (fun t z => (hc' t).2 z (by simp [htop]))
  let e := d.comp (powMonoidHom 2)
  have ee (t) : (e t : G) = (d t : G) * (d t : G) := by
    change (d (t ^ 2) : G) = _
    rw [pow_two, map_mul, Subgroup.coe_mul]
  choose f hf using fun t => hs _ (hcd t)
  have hf' (t) : A.read (e t) = Matrix.diagonal (f t) := by rw [ee,hf]
  have hi (t) : A.read g * torus .even K (L.level + L.level) (Geometry.unitMap K t) =
      Matrix.diagonal (f t) * A.read g := by
    rw [← hf', ← hr.1.2.2]
    change A.read g * _ = A.read ((d (t ^ 2) : G) * g)
    rw [hcgd, inv_mul_cancel_right, hr.1.2.2, hc]
    congr 1
    change torus _ _ _ (Geometry.unitMap K t) = torus _ _ L.level (Geometry.unitMap K (t ^ 2))
    rw [map_pow]
    unfold torus
    congr 1
    funext j
    rw [exp_add, Units.val_pow_eq_pow_val, pow_two, mul_zpow, zpow_add₀ (Units.ne_zero _)]
  have hi₂ := hi (Geometry.two F)
  rw [Geometry.map_two] at hi₂
  have ho₂ := ho (e (Geometry.two F))
  rw [hf'] at ho₂
  obtain ⟨a,ha⟩ := match_of_diagonal hd ho₂ hi₂
  refine ⟨a,ha,center_half (he _ ⟨e, fun t => ?_, fun t => ⟨by simp [htop],fun z _ =>
    hcd (t ^ 2) z⟩, Subgroup.mem_center_iff.mpr (fun z => (hcd ((-1 : Fˣ) ^ 2) z).eq.symm)⟩)⟩
  rw [hf']
  exact diag_of_match hd ha _ (hi t)

omit [CharZero K] in
private theorem read_comm (hf : A.Faithful) (z : D.M) (hz : ∀ w : D.M, Commute z w)
    {b : G} (hb : b ∈ D.M) : A.read z.val * A.read b = A.read b * A.read z.val := by
  rw [← hf.2.2, ← hf.2.2]
  exact congrArg (fun u : D.M => A.read u.val) (hz ⟨b,hb⟩).eq

end Transport

private def probe (m : ℕ) : Lattice (m + 1) := fun i => (m : ℤ) - i.val

private theorem probe_eq {m : ℕ} (i j : I (m + 1))
    (h : exponent .even (probe m) i = exponent .even (probe m) j) : i = j ∨ i = j.rev := by
  rcases Geometry.halves i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;>
    rcases Geometry.halves j with ⟨j,rfl⟩ | ⟨j,rfl⟩ <;>
      simp only [exp_rev, exponent_left, probe] at h <;>
      have he : i = j := by omega
  all_goals subst j; simp

open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic splitGram transpose_mul_monomial_mul_apply)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints _root_.Matrix

section Orthogonal
attribute [local instance] SplitBC.padic_charZero
attribute [local implicit_reducible] Kind.dim SplitBC.size
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}
  {K : Type v} [Field K] [CharZero K] [Algebra F.Carrier K] {r : K}
  (hr : r ^ 2 = algebraMap F.Carrier K d.val)

private theorem read_isometry (g : points m d) : Isometry ((frame m d r hr).read g) := by
  intro i j
  have h := congrArg (fun Y => Y i j) (Geometry.read_form F hr g)
  rw [splitGram, transpose_mul_monomial_mul_apply, SelfDualBlocks.monomial_apply] at h
  simpa only [Pi.one_apply, Units.val_one, Fin.revPerm_apply, mul_one] using h

private theorem read_det (g : points m d) : ((frame m d r hr).read g).det = 1 := by
  have h : GeneralLinear.determinant (Geometry.bc K g.val) = 1 := by
    change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map _ g.val) = 1
    rw [Matrix.GeneralLinearGroup.map_det]
    exact (congrArg (Geometry.unitMap K) (show GeneralLinear.determinant g.val = 1 from
      g.property.2)).trans (map_one _)
  have h' : GeneralLinear.determinant (Geometry.readGL hr g.val) = 1 := by
    rw [Geometry.readGL, map_mul, map_mul, map_inv, h, mul_one, inv_mul_cancel]
  exact congrArg Units.val h'

private theorem central_square (s : StandardFlag m d) :
    DiagSquare (frame m d r hr) (standardParabolic F s) := by
  intro z hz
  have hf := Geometry.faithful (m := m) hr
  rw [hf.2.2]
  apply diagonal_sq (read_isometry F hr z.val)
  obtain ⟨b,hb⟩ := Geometry.diag_point hr (probe m)
    (fun _ => (Geometry.swap_fix _).mpr (by simp [probe])) (Geometry.two F.Carrier)
  rw [Geometry.map_two] at hb
  have hm : b ∈ (standardParabolic F s).M := by
    rw [Geometry.mem_iff F hr, hb]
    intro i j he
    exact Matrix.diagonal_apply_ne _ (by rintro rfl; exact he rfl)
  have h := read_comm hf z hz hm
  rw [hb] at h
  intro i j he he'
  by_contra hn
  have e := Geometry.two_inj (K := K) (intertwine h hn).symm
  exact (probe_eq i j e).elim he he'

end Orthogonal

section Classification
variable {G : Type*} [Group G] [TopologicalSpace G] {D E : Parabolic G}
  {K : Type*} [Field K] [CharZero K] {m : ℕ} {A : Frame .even (m + 1) K G} {g : G}
  {S T : Levi .even (m + 1)}

private theorem matches_matrix (a : Signed n) {X : Matrix (I n) (I n) K} :
    Matches (matrix .even K a * X) x (a.act x) ↔ Matches X x x := by
  have entry (i j : I n) : (matrix .even K a * X) (P a i) j = coeff .even K a i * X i j := by
    rw [Matrix.mul_apply, Fintype.sum_eq_single i]
    · rw [matrix, ite_eq_left (show row .even a i = P a i from rfl)]
    · intro k hk
      rw [matrix, ite_eq_right (show row .even a k ≠ P a i from (P a).injective.ne hk), zero_mul]
  constructor
  · intro h i j hij
    rw [← exp_perm a x i]
    apply h
    rw [entry]
    exact mul_ne_zero (BC.Transporter.coeff_ne K _ _ _) hij
  · intro h i j hij
    obtain ⟨i,rfl⟩ := (P a).surjective i
    rw [entry] at hij
    rw [exp_perm, h i j (right_ne_zero_of_mul hij)]

omit [CharZero K] in
private theorem matches_unique {X : Matrix (I n) (I n) K} (hd : X.det = 1)
    {y z : Lattice n} (hy : Matches X x y) (hz : Matches X x z) : y = z := by
  obtain ⟨σ,hσ⟩ := transversal hd
  funext i
  obtain ⟨j,hj⟩ := σ.surjective (left .even i)
  rw [← exponent_left .even y i, ← exponent_left .even z i, ← hj, hy _ _ (hσ j), hz _ _ (hσ j)]

omit [CharZero K] in
private theorem carries_mul {z b : G} (hz : A.CarriesConnected D E z)
    (hb : b ∈ D.M ⊓ A.connected) : A.CarriesConnected D E (z * b) := by
  intro y
  rw [mul_inv_rev, mul_assoc z b y, ← mul_assoc, mul_assoc z (b * y), ← hz]
  let H := D.M ⊓ A.connected
  constructor
  · exact fun h => H.mul_mem (H.mul_mem hb h) (H.inv_mem hb)
  · intro h
    have hh := H.mul_mem (H.mul_mem (H.inv_mem hb) h) hb
    simpa only [← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] using hh

omit [TopologicalSpace G] in
private theorem relative_match (hs : S.Standard) (ht : T.Standard) (hgal : S.galois = T.galois)
    (ho : Isometry (A.read g)) (hd : (A.read g).det = 1)
    (h : ∃ a : Signed (m + 1), Matches (A.read g) S.level (a.act S.level) ∧
      a.act S.level ∈ T.splitCenter)
    (h' : ∃ a : Signed (m + 1), a.act T.level ∈ S.splitCenter) :
    ∃ a : Signed (m + 1), Even a.flips.card ∧ S.Relative T a ∧ Matches (A.read g) S.level
      (a.act S.level) := by
  obtain ⟨a,ha,hc⟩ := h
  obtain ⟨b,hb,hp⟩ := positive_action (L := S) ⟨a,rfl⟩
  rw [← hb] at ha hc
  obtain ⟨c,he,hcb,hpc⟩ := even_action ho hd hs b ha hp
  rw [← hcb] at ha hc
  refine ⟨c,he,relative_of_pos hs ht hgal hc (Finset.eq_of_subset_of_card_le ?_ ?_).symm,ha⟩
  · exact pos_le hc hpc
  · obtain ⟨z,hz⟩ := h'
    obtain ⟨w,hw,hpw⟩ := positive_action (L := T) ⟨z,rfl⟩
    rw [← hw] at hz
    exact (Finset.card_image_le).trans ((Finset.card_le_card (pos_le hz hpw)).trans
      Finset.card_image_le)

private theorem classify {F : Type*} [Field F] [CharZero F] [Algebra F K]
    (htop : A.connected = ⊤) (hboth : A.both = false) (hgal : S.galois = T.galois)
    (hs : A.Realizes S D F) (ht : A.Realizes T E F) (hes : A.Exhausts S D F)
    (het : A.Exhausts T E F) (htr : A.Transport S T D E)
    (ho : ∀ z, Isometry (A.read z)) (hd : ∀ z, (A.read z).det = 1)
    (hsq : DiagSquare A D) (htq : DiagSquare A E)
    (hm : ∀ z, z ∈ D.M ↔ Matches (A.read z) S.level S.level) : A.Classifies S T D E := by
  intro g
  constructor
  · intro hg
    have h : Frame.Carries D E g := by
      simpa only [Frame.Carries, Frame.CarriesConnected, htop, inf_top_eq] using hg
    have hf := match_center htop hs het ho (hd _) htq h
    obtain ⟨w,_,hw⟩ := match_center htop ht hes ho (hd _) hsq (carries_inv h)
    obtain ⟨a,he,hr,ha⟩ := relative_match hs.2.1 ht.2.1 hgal (ho g) (hd g) hf ⟨w,hw⟩
    have hal : A.Allows a := fun _ _ => he
    obtain ⟨z,hz,_⟩ := htr a hal hr
    have hfct : A.read g = matrix .even K a * A.read (z⁻¹ * g) := by
      rw [← hz, ← hs.1.2.2, mul_inv_cancel_left]
    refine ⟨a,⟨hal,hr,z⁻¹ * g,?_,hfct⟩,?_⟩
    · rw [htop, inf_top_eq, hm, ← matches_matrix a, ← hfct]
      exact ha
    · rintro b ⟨hbl,hbr,y,hy,hy'⟩
      have hb := (matches_matrix b).mpr ((hm y).mp hy.1)
      rw [← hy'] at hb
      apply unique_action hs.2.1 hbr.2.2 hr.2.2 (matches_unique (hd g) hb ha)
      rw [ZMod.natCast_eq_zero_iff_even.mpr (hbl rfl hboth),
        ZMod.natCast_eq_zero_iff_even.mpr he]
  · rintro ⟨a,⟨hal,hr,b,hb,he⟩,_⟩
    obtain ⟨z,hz,hc,_⟩ := htr a hal hr
    rw [← hz, ← hs.1.2.2] at he
    rw [hs.1.1 he]
    exact carries_mul hc hb

end Classification

attribute [local instance] SplitBC.padic_charZero

theorem of_geometry (h : GeometryStatement.{u,v}) : ClassifiesStatement.{u,v} := by
  intro p hp F m d K hK hK' hFK r hr s t
  obtain ⟨hs,hes,htr⟩ := h F m d K r hr s
  obtain ⟨ht,het,_⟩ := h F m d K r hr t
  refine classify rfl rfl rfl hs ht hes het (htr t) (read_isometry F hr) (read_det F hr)
    (central_square F hr s) (central_square F hr t) ?_
  intro z
  rw [Geometry.mem_iff F hr]
  constructor
  · exact fun hz i j hn => Classical.byContradiction fun ne => hn (hz _ _ ne)
  · exact fun hz i j ne => Classical.byContradiction fun hn => ne (hz _ _ hn)

end Classification

/-- An even special orthogonal transporter has a unique relative action modulo the Levi. -/
theorem classifies : ClassifiesStatement.{u,v} := Classification.of_geometry geometry

end Langlands.Endoscopy.ClassicalTits.Even
