import Langlands.Stabilization.Global.EvenCentre
import Langlands.Endoscopy.Classical.EvenOrthogonalGeometry
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination

/-! # The fixed centre of the even orthogonal dual: proof

In dimension two the fixed elements are found in coordinates from commutation
with the reflection `epsilon`. In dimension at least four the central elements
are found from an orthonormal basis and signed permutations of it.
-/

noncomputable section

namespace Langlands.Stabilization.Global

open Endoscopy.EvenOrthogonal

universe u

/-! ### Generalities on the dual group -/

private theorem apply_comm {m : ℕ} {g z : dual m} (h : g * z = z * g) (v : Space m ℂ) :
    g.val.val (z.val.val v) = z.val.val (g.val.val v) :=
  congrArg (fun w : dual m => w.val.val v) h

private theorem ext_of_apply {m : ℕ} {z w : dual m} (h : ∀ v, z.val.val v = w.val.val v) :
    z = w :=
  Subtype.ext (Subtype.ext (LinearEquiv.ext h))

private theorem form_symm (m : ℕ) (x y : Space m ℂ) :
    form m (1 : ℂˣ) x y = form m (1 : ℂˣ) y x := by
  rw [(form m (1 : ℂˣ)).conj_swap x y]
  simp

private theorem card_index (m : ℕ) : Fintype.card (Index m) = (m + 1) + (m + 1) := by
  simp [Index, Half]

/-- The scalar `-1` lies in the special orthogonal group of even dimension. -/
private theorem exists_neg (m : ℕ) : ∃ n : dual m, ∀ v, n.val.val v = -v := by
  let f : Space m ℂ ≃ₗ[ℂ] Space m ℂ := LinearEquiv.neg ℂ
  have hf : f ∈ (form m (1 : ℂˣ)).isometryGroup := by
    intro x y
    change form m (1 : ℂˣ) (-x) (-y) = form m (1 : ℂˣ) x y
    rw [EpsilonHermitianForm.map_neg_left, EpsilonHermitianForm.map_neg_right, neg_neg]
  refine ⟨⟨⟨f, hf⟩, ?_⟩, fun v => rfl⟩
  rw [MonoidHom.mem_ker]
  change LinearEquiv.det f = 1
  apply Units.ext
  rw [LinearEquiv.coe_det, Units.val_one]
  have hlin : (f : Space m ℂ →ₗ[ℂ] Space m ℂ) = (-1 : ℂ) • LinearMap.id :=
    LinearMap.ext fun v => by simp [f]
  rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fintype_fun_eq_card,
    card_index, Even.neg_one_pow ⟨m + 1, rfl⟩]

/-- Scalar elements are central and fixed by every twist. -/
private theorem scalar_mem {Γ : Type*} [Group Γ] {m : ℕ} (η : Γ →* ℤˣ) (z : dual m) (c : ℂ)
    (hz : ∀ v, z.val.val v = c • v) :
    z ∈ Subgroup.center (dual m) ∧ ∀ γ, twist m η γ z = z := by
  refine ⟨Subgroup.mem_center_iff.mpr fun g => ext_of_apply fun v => ?_, fun γ => ?_⟩
  · change g.val.val (z.val.val v) = z.val.val (g.val.val v)
    rw [hz, hz, map_smul]
  · apply ext_of_apply
    intro v
    change ((MulAut.conjNormal (component m (1 : ℂˣ) (η γ))) z).val.val v = z.val.val v
    rw [MulAut.conjNormal_apply]
    set k := component m (1 : ℂˣ) (η γ)
    change k.val (z.val.val ((k⁻¹ : full m (1 : ℂˣ)).val v)) = z.val.val v
    rw [hz, hz, map_smul, EpsilonHermitianForm.isometryGroup_coe_inv_apply]

/-! ### Dimension two -/

local notation "L" => (Sum.inl none : Index 0)
local notation "R" => (Sum.inr none : Index 0)

private theorem binary_cases (i : Index 0) : i = L ∨ i = R := by
  rcases i with (_ | i) | (_ | i) <;> simp <;> exact Fin.elim0 i

private theorem binary_det (A : Matrix (Index 0) (Index 0) ℂ) :
    A.det = A L L * A R R - A L R * A R L := by
  let e : Fin 2 ≃ Index 0 :=
    { toFun := ![L, R]
      invFun := Sum.elim (fun _ => 0) (fun _ => 1)
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; rcases binary_cases i with rfl | rfl <;> rfl }
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  rfl

private theorem binary_form (v w : Space 0 ℂ) :
    form 0 (1 : ℂˣ) v w = 2 * (v L * w L - v R * w R) := by
  change pairing 0 (1 : ℂˣ) v w = _
  simp [pairing]

private theorem reflect_apply {m : ℕ} (w : Space m ℂ) (i : Index m) :
    reflect m ℂ w i = if i = .inr none then -w i else w i := rfl

private theorem reflect_reflect {m : ℕ} (w : Space m ℂ) : reflect m ℂ (reflect m ℂ w) = w := by
  funext i
  by_cases h : i = .inr none <;> simp [reflect_apply, h]

/-- In dimension two an element commuting with the reflection is a scalar sign. -/
private theorem binary_scalar (z : dual 0)
    (hz : ∀ v, reflect 0 ℂ (z.val.val v) = z.val.val (reflect 0 ℂ v)) :
    ∃ c : ℂ, c * c = 1 ∧ ∀ v, z.val.val v = c • v := by
  set Z := z.val.val with hZ
  have hiso : ∀ x y, form 0 (1 : ℂˣ) (Z x) (Z y) = form 0 (1 : ℂˣ) x y := z.val.property
  have hdet : LinearEquiv.det Z = 1 := MonoidHom.mem_ker.mp z.property
  have hLR : (L : Index 0) ≠ R := Sum.inl_ne_inr
  obtain ⟨eL, heL⟩ : ∃ e : Space 0 ℂ, e = Pi.single L 1 := ⟨_, rfl⟩
  obtain ⟨eR, heR⟩ : ∃ e : Space 0 ℂ, e = Pi.single R 1 := ⟨_, rfl⟩
  have heLL : eL L = 1 := by rw [heL]; simp
  have heLR : eL R = 0 := by rw [heL]; simp [hLR.symm]
  have heRL : eR L = 0 := by rw [heR]; simp [hLR]
  have heRR : eR R = 1 := by rw [heR]; simp
  have hreflL : reflect 0 ℂ eL = eL := by
    funext i
    rcases binary_cases i with rfl | rfl
    · rw [reflect_apply, ite_eq_right hLR]
    · rw [reflect_apply, ite_eq_left rfl, heLR, neg_zero]
  have hreflR : reflect 0 ℂ eR = -eR := by
    funext i
    rcases binary_cases i with rfl | rfl
    · rw [reflect_apply, ite_eq_right hLR, Pi.neg_apply, heRL, neg_zero]
    · rw [reflect_apply, ite_eq_left rfl, Pi.neg_apply]
  have h1 : Z eL R = 0 := by
    have := congrFun (hz eL) R
    rw [hreflL, reflect_apply, ite_eq_left rfl] at this
    linear_combination (-1 / 2 : ℂ) * this
  have h2 : Z eR L = 0 := by
    have := congrFun (hz eR) L
    rw [hreflR, map_neg, reflect_apply, ite_eq_right hLR, Pi.neg_apply] at this
    linear_combination (1 / 2 : ℂ) * this
  obtain ⟨a, ha⟩ : ∃ a, Z eL L = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, Z eR R = b := ⟨_, rfl⟩
  have haa : a * a = 1 := by
    have := hiso eL eL
    rw [binary_form, binary_form, ha, h1, heLL, heLR] at this
    linear_combination this / 2
  have hab : a * b = 1 := by
    have hd : (LinearMap.toMatrix' (Z : Space 0 ℂ →ₗ[ℂ] Space 0 ℂ)).det = 1 := by
      rw [LinearMap.det_toMatrix', ← LinearEquiv.coe_det, hdet, Units.val_one]
    rw [binary_det] at hd
    simp only [LinearMap.toMatrix'_apply, LinearEquiv.coe_coe] at hd
    rw [← heL, ← heR, ha, hb, h1, h2] at hd
    linear_combination hd
  have hba : b = a := by linear_combination (-b) * haa + a * hab
  have hL : Z eL = a • eL := by
    funext j
    rcases binary_cases j with rfl | rfl
    · rw [Pi.smul_apply, ha, heLL, smul_eq_mul, mul_one]
    · rw [Pi.smul_apply, h1, heLR, smul_zero]
  have hR : Z eR = a • eR := by
    funext j
    rcases binary_cases j with rfl | rfl
    · rw [Pi.smul_apply, h2, heRL, smul_zero]
    · rw [Pi.smul_apply, hb, hba, heRR, smul_eq_mul, mul_one]
  refine ⟨a, haa, ?_⟩
  have hlin : (Z : Space 0 ℂ →ₗ[ℂ] Space 0 ℂ) = a • LinearMap.id := by
    apply (Pi.basisFun ℂ (Index 0)).ext
    intro i
    rw [Pi.basisFun_apply, LinearEquiv.coe_coe, LinearMap.smul_apply, LinearMap.id_apply]
    rcases binary_cases i with rfl | rfl
    · rw [← heL, hL]
    · rw [← heR, hR]
  intro v
  exact LinearMap.congr_fun hlin v

/-! ### Dimension at least four -/

/-- The complex form has an orthonormal basis. -/
private theorem exists_orthonormal (m : ℕ) :
    ∃ b : Module.Basis (Fin (Module.finrank ℂ (Space m ℂ))) ℂ (Space m ℂ),
      ∀ i j, form m (1 : ℂˣ) (b i) (b j) = if i = j then 1 else 0 := by
  have hna : ¬ EpsilonHermitianForm.IsAlternatingCase (_root_.RingInvo.id ℂ) (1 : ℤˣ) := by
    intro h
    have := congrArg Units.val h.1
    norm_num at this
  obtain ⟨b, ho, hn⟩ :=
    EpsilonHermitianForm.exists_orthogonal_basis hna (form_nondegenerate m (1 : ℂˣ))
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (form m (1 : ℂˣ) (b i) (b i))⁻¹ two_pos
  have hr0 : ∀ i, r i ≠ 0 := by
    intro i h0
    have := hr i
    rw [h0, zero_pow two_ne_zero] at this
    exact (inv_ne_zero (hn i)) this.symm
  refine ⟨b.unitsSMul (fun i => Units.mk0 (r i) (hr0 i)), fun i j => ?_⟩
  rw [Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply, Units.smul_mk0, Units.smul_mk0,
    EpsilonHermitianForm.map_smul_left, EpsilonHermitianForm.map_smul_right,
    RingInvo.conj_id_apply]
  split_ifs with hij
  · subst hij
    calc r i * (form m (1 : ℂˣ) (b i) (b i) * r i)
        = r i ^ 2 * form m (1 : ℂˣ) (b i) (b i) := by ring
      _ = 1 := by rw [hr i, inv_mul_cancel₀ (hn i)]
  · rw [ho i j hij]
    ring

/-- A signed permutation of an orthonormal basis with determinant one lies in the dual. -/
private theorem exists_signed {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ (Space m ℂ))
    (hb : ∀ i j, form m (1 : ℂˣ) (b i) (b j) = if i = j then 1 else 0)
    (π : Equiv.Perm ι) (s : ι → ℂ) (hs : ∀ k, s k * s k = 1)
    (hdet : ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ k, s k = 1) :
    ∃ g : dual m, ∀ j, g.val.val (b j) = s j • b (π.symm j) := by
  let A : Matrix ι ι ℂ := (Matrix.diagonal s).submatrix π id
  have hA : A.det = 1 := by
    rw [Matrix.det_permute, Matrix.det_diagonal]
    exact hdet
  let f : Space m ℂ ≃ₗ[ℂ] Space m ℂ := Matrix.toLinearEquiv b A (by rw [hA]; exact isUnit_one)
  have hf : ∀ j, f (b j) = s j • b (π.symm j) := by
    intro j
    rw [Matrix.toLinearEquiv_apply, Matrix.toLin_self, Finset.sum_eq_single (π.symm j)]
    · simp [A]
    · intro i _ hi
      have : π i ≠ j := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
      simp [A, this]
    · simp
  have hiso : f ∈ (form m (1 : ℂˣ)).isometryGroup := by
    apply EpsilonHermitianForm.mem_isometryGroup_of_basis b
    intro i j
    rw [hf, hf, EpsilonHermitianForm.map_smul_left, EpsilonHermitianForm.map_smul_right, hb, hb,
      RingInvo.conj_id_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
      exact hs i
    · have : π.symm i ≠ π.symm j := fun h => hij (π.symm.injective h)
      rw [ite_eq_right this, ite_eq_right hij, zero_mul, mul_zero]
  refine ⟨⟨⟨f, hiso⟩, ?_⟩, hf⟩
  rw [MonoidHom.mem_ker]
  change LinearEquiv.det f = 1
  apply Units.ext
  rw [LinearEquiv.coe_det, Units.val_one]
  have hlin : (f : Space m ℂ →ₗ[ℂ] Space m ℂ) = Matrix.toLin b b A := LinearMap.ext fun x => rfl
  rw [hlin, LinearMap.det_toLin, hA]

/-- With an orthonormal basis of at least three vectors, a central element is a scalar sign. -/
private theorem scalar_of_basis {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ (Space m ℂ))
    (hb : ∀ i j, form m (1 : ℂˣ) (b i) (b j) = if i = j then 1 else 0)
    (h3 : 3 ≤ Fintype.card ι) (z : dual m) (hz : ∀ g : dual m, g * z = z * g) :
    ∃ c : ℂ, c * c = 1 ∧ ∀ v, z.val.val v = c • v := by
  set Z := z.val.val with hZ
  have hc : ∀ (g : dual m) v, g.val.val (Z v) = Z (g.val.val v) :=
    fun g v => apply_comm (hz g) v
  have hiso : ∀ (g : dual m) x y,
      form m (1 : ℂˣ) (g.val.val x) (g.val.val y) = form m (1 : ℂˣ) x y :=
    fun g => g.val.property
  have hthird : ∀ i j : ι, ∃ k, k ≠ i ∧ k ≠ j := by
    intro i j
    by_contra hcon
    have hsub : (Finset.univ : Finset ι) ⊆ {i, j} := by
      intro k _
      by_cases hki : k = i
      · simp [hki]
      · by_cases hkj : k = j
        · simp [hkj]
        · exact absurd ⟨k, hki, hkj⟩ hcon
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ] at h1
    have h2 := Finset.card_le_two (a := i) (b := j)
    omega
  have hoff : ∀ i j, i ≠ j → form m (1 : ℂˣ) (Z (b i)) (b j) = 0 := by
    intro i j hij
    obtain ⟨k, hki, hkj⟩ := hthird i j
    let s : ι → ℂ := fun l => (if l = i then -1 else 1) * (if l = k then -1 else 1)
    have hs : ∀ l, s l * s l = 1 := by
      intro l
      simp only [s]
      split_ifs <;> norm_num
    have hprod : ((Equiv.Perm.sign (Equiv.refl ι) : ℤ) : ℂ) * ∏ l, s l = 1 := by
      simp only [s, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ]
      simp
    obtain ⟨g, hg⟩ := exists_signed b hb (Equiv.refl _) s hs hprod
    have hgi : g.val.val (b i) = -b i := by
      rw [hg]
      simp [s, Ne.symm hki]
    have hgj : g.val.val (b j) = b j := by
      rw [hg]
      simp [s, Ne.symm hij, Ne.symm hkj]
    have key := hiso g (Z (b i)) (b j)
    rw [hc, hgi, hgj, map_neg, EpsilonHermitianForm.map_neg_left] at key
    linear_combination (-1 / 2 : ℂ) * key
  have hdiag : ∀ i j, i ≠ j →
      form m (1 : ℂˣ) (Z (b i)) (b i) = form m (1 : ℂˣ) (Z (b j)) (b j) := by
    intro i j hij
    let s : ι → ℂ := fun l => if l = j then -1 else 1
    have hs : ∀ l, s l * s l = 1 := by
      intro l
      simp only [s]
      split_ifs <;> norm_num
    have hprod : ((Equiv.Perm.sign (Equiv.swap i j) : ℤ) : ℂ) * ∏ l, s l = 1 := by
      rw [Equiv.Perm.sign_swap hij]
      simp [s]
    obtain ⟨g, hg⟩ := exists_signed b hb (Equiv.swap i j) s hs hprod
    have hgi : g.val.val (b i) = b j := by
      rw [hg]
      simp [s, hij]
    have key := hiso g (Z (b i)) (b i)
    rw [hc, hgi] at key
    exact key.symm
  obtain ⟨i0⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c, hcdef⟩ : ∃ c, form m (1 : ℂˣ) (Z (b i0)) (b i0) = c := ⟨_, rfl⟩
  have hcol : ∀ i, Z (b i) = c • b i := by
    intro i
    have hcii : form m (1 : ℂˣ) (Z (b i)) (b i) = c := by
      by_cases h : i = i0
      · rw [h, hcdef]
      · rw [hdiag i i0 h, hcdef]
    apply (form_nondegenerate m (1 : ℂˣ)).ext_right
    intro x
    have hfun : (form m (1 : ℂˣ)).flipApply (Z (b i)) =
        (form m (1 : ℂˣ)).flipApply (c • b i) := by
      apply b.ext
      intro l
      rw [EpsilonHermitianForm.flipApply_apply, EpsilonHermitianForm.flipApply_apply,
        form_symm m (b l) (Z (b i)), EpsilonHermitianForm.map_smul_right, hb,
        RingInvo.conj_id_apply]
      by_cases hl : l = i
      · subst hl
        rw [hcii, ite_eq_left rfl, one_mul]
      · rw [hoff i l (Ne.symm hl), ite_eq_right hl, zero_mul]
    exact LinearMap.congr_fun hfun x
  have hall : ∀ v, Z v = c • v := by
    have hlin : (Z : Space m ℂ →ₗ[ℂ] Space m ℂ) = c • LinearMap.id :=
      b.ext fun i => by
        rw [LinearEquiv.coe_coe, hcol]
        rfl
    intro v
    exact LinearMap.congr_fun hlin v
  refine ⟨c, ?_, hall⟩
  have key := hiso z (b i0) (b i0)
  change form m (1 : ℂˣ) (Z (b i0)) (Z (b i0)) = _ at key
  rw [hall, EpsilonHermitianForm.map_smul_left, EpsilonHermitianForm.map_smul_right, hb,
    ite_eq_left rfl, RingInvo.conj_id_apply] at key
  linear_combination key

/-- In dimension at least four a central element is a scalar sign. -/
private theorem central_scalar {m : ℕ} (hm : m ≠ 0) (z : dual m)
    (hz : ∀ g : dual m, g * z = z * g) :
    ∃ c : ℂ, c * c = 1 ∧ ∀ v, z.val.val v = c • v := by
  obtain ⟨b, hb⟩ := exists_orthonormal m
  have hcard : Fintype.card (Fin (Module.finrank ℂ (Space m ℂ))) = (m + 1) + (m + 1) := by
    rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, card_index]
  exact scalar_of_basis b hb (by omega) z hz

/-! ### The fixed centre -/

/-- The Galois-fixed centre of the even orthogonal dual consists of the two scalar signs. -/
theorem evenFixedCentre : EvenFixedCentreStatement.{u} := by
  intro Γ _ m η hη
  -- A fixed central element is a scalar sign.
  have hfwd : ∀ z : dual m, z ∈ Subgroup.center (dual m) → (∀ γ, twist m η γ z = z) →
      ∃ c : ℂ, c * c = 1 ∧ ∀ v, z.val.val v = c • v := by
    intro z hz hfix
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨γ, hγ⟩ : ∃ γ, η γ ≠ 1 := by
        by_contra hcon
        apply hη rfl
        refine MonoidHom.ext fun γ => ?_
        by_contra h
        exact hcon ⟨γ, h⟩
      have hγ' : η γ = -1 := (Int.units_eq_one_or (η γ)).resolve_left hγ
      apply binary_scalar z
      intro v
      have he : (epsilon 0 (1 : ℂˣ))⁻¹ = epsilon 0 (1 : ℂˣ) := by
        apply Subtype.ext
        exact LinearEquiv.ext fun v => rfl
      have hfix' := congrArg (fun w : dual 0 => w.val.val (reflect 0 ℂ v)) (hfix γ)
      change ((MulAut.conjNormal (component 0 (1 : ℂˣ) (η γ))) z).val.val (reflect 0 ℂ v) =
        z.val.val (reflect 0 ℂ v) at hfix'
      rw [MulAut.conjNormal_apply, hγ'] at hfix'
      have hc : component 0 (1 : ℂˣ) (-1) = epsilon 0 (1 : ℂˣ) := by simp [component]
      rw [hc, he] at hfix'
      change reflect 0 ℂ (z.val.val (reflect 0 ℂ (reflect 0 ℂ v))) =
        z.val.val (reflect 0 ℂ v) at hfix'
      rw [reflect_reflect] at hfix'
      exact hfix'
    · exact central_scalar (Nat.pos_iff_ne_zero.mp hm) z (Subgroup.mem_center_iff.mp hz)
  have key : ∀ z : dual m, (z ∈ Subgroup.center (dual m) ∧ ∀ γ, twist m η γ z = z) ↔
      ((∀ v, z.val.val v = v) ∨ (∀ v, z.val.val v = -v)) := by
    intro z
    constructor
    · rintro ⟨hz, hfix⟩
      obtain ⟨c, hcc, hc⟩ := hfwd z hz hfix
      rcases mul_self_eq_one_iff.mp hcc with rfl | rfl
      · left
        intro v
        rw [hc, one_smul]
      · right
        intro v
        rw [hc, neg_one_smul]
    · rintro (h | h)
      · exact scalar_mem η z 1 fun v => by rw [h, one_smul]
      · exact scalar_mem η z (-1) fun v => by rw [h, neg_one_smul]
  obtain ⟨n, hn⟩ := exists_neg m
  have hne : (1 : dual m) ≠ n := by
    intro h
    have hv := congrArg (fun w : dual m => w.val.val (Pi.single (.inl none) 1)) h
    simp only [hn] at hv
    have := congrFun hv (.inl none)
    change (1 : ℂ) = -1 at this
    norm_num at this
  intro Z
  have hZ : ∀ z, z ∈ Z ↔ ((∀ v, z.val.val v = v) ∨ (∀ v, z.val.val v = -v)) := key
  refine ⟨?_, hZ⟩
  have hset : Z = {1, n} := by
    ext z
    rw [hZ, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro (h | h)
      · left
        exact ext_of_apply fun v => h v
      · right
        exact ext_of_apply fun v => (h v).trans (hn v).symm
    · rintro (rfl | rfl)
      · left
        intro v
        rfl
      · right
        exact hn
  rw [hset, Nat.card_coe_set_eq, Set.ncard_pair hne]

end Langlands.Stabilization.Global
