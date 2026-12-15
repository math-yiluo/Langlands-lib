import Langlands.Endoscopy.Classical.EvenOrthogonalStatement
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Split coordinates and descent for the even orthogonal group -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal

open GroupScheme.OrthogonalMatrix _root_.Matrix
open scoped _root_.Matrix

namespace Source
variable {m : ℕ} {F K : Type*} [Field F] [Field K] {d : Fˣ} {r : K}
local notation "L" => Sum.inl (none : Half m)
local notation "R" => Sum.inr (none : Half m)
local notation "J" => polarMatrix (Half m) K
local notation "E" => middleSwap m K
local notation "C" => changeBasis m r

/-! ## Gram matrices in rational and split coordinates -/

private theorem expand (v : Space m F) :
    (∑ i, v i • (Pi.single i 1 : Space m F)) = v := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private theorem gram_eval (d : Fˣ) (v w : Space m F) :
    v ⬝ᵥ gram m d *ᵥ w = form m d v w := by
  conv_rhs => rw [← expand v, ← expand w]
  rw [dotProduct_mulVec]
  simp only [dotProduct, vecMul, gram, of_apply, EpsilonHermitianForm.map_sum_left,
    EpsilonHermitianForm.map_smul_left, EpsilonHermitianForm.map_sum_right,
    EpsilonHermitianForm.map_smul_right]
  rfl

private theorem pull_eval (B G : Matrix (Index m) (Index m) K) (v w : Space m K) :
    v ⬝ᵥ (Bᵀ * G * B) *ᵥ w = (B *ᵥ v) ⬝ᵥ G *ᵥ (B *ᵥ w) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

private theorem eval_single (B : Matrix (Index m) (Index m) K) (i j : Index m) :
    Pi.single i 1 ⬝ᵥ B *ᵥ Pi.single j 1 = B i j := by
  simp

private theorem gram_preserved (g : full m d) : (matrix g)ᵀ * gram m d * matrix g = gram m d := by
  ext i j
  rw [← eval_single ((matrix g)ᵀ * gram m d * matrix g), ← eval_single (gram m d),
    pull_eval, gram_eval, gram_eval,
    matrix, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  exact g.property _ _

private theorem realize {B : Matrix (Index m) (Index m) F} (hu : IsUnit B)
    (h : Bᵀ * gram m d * B = gram m d) : ∃ g : full m d, matrix g = B := by
  let e := B.toLinearEquiv' hu.invertible
  have he : e ∈ full m d := by
    intro x y
    change form m d (B *ᵥ x) (B *ᵥ y) = form m d x y
    rw [← gram_eval, ← gram_eval, ← pull_eval, h]
  refine ⟨⟨e, he⟩, ?_⟩
  exact Matrix.toLin'.symm_apply_apply B

private theorem change_apply (r : K) (v : Space m K) :
    (changeBasis m r *ᵥ v) L = v L + r * v R ∧
    (changeBasis m r *ᵥ v) R = v L - r * v R ∧
    ∀ i : Fin m, (changeBasis m r *ᵥ v) (.inl (some i)) = v (.inl (some i)) ∧
      (changeBasis m r *ᵥ v) (.inr (some i)) = v (.inr (some i)) := by
  simp [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_option, changeBasis,
    ite_mul, sub_eq_add_neg]

private theorem axis_eq [CharZero K] (hr : r ≠ 0) {x y z t : K}
    (h : x + r*y = z + r*t) (k : x - r*y = z - r*t) : x = z ∧ y = t := by
  have hx : x = z := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
    calc 2*x = (x+r*y)+(x-r*y) := by ring
         _ = 2*z := by rw [h,k]; ring
  exact ⟨hx, mul_left_cancel₀ hr (add_left_cancel (hx ▸ h : z + r*y = z + r*t))⟩

private theorem unit_change [CharZero K] (m : ℕ) (hr : r ≠ 0) : IsUnit (changeBasis m r) := by
  apply mulVec_injective_iff_isUnit.mp
  intro v w h
  have hv := change_apply r v
  have hw := change_apply r w
  rw [h] at hv
  have ha := axis_eq hr (hv.1.symm.trans hw.1) (hv.2.1.symm.trans hw.2.1)
  funext i
  rcases i with (_|i)|(_|i)
  · exact ha.1
  · exact (hv.2.2 i).1.symm.trans (hw.2.2 i).1
  · exact ha.2
  · exact (hv.2.2 i).2.symm.trans (hw.2.2 i).2

private theorem polar_apply (v : Space m K) (i : Index m) :
    (J *ᵥ v) i = v i.swap := by
  cases i <;> simp [mulVec, dotProduct, Fintype.sum_sum_type, polarMatrix, one_apply, ite_mul]

private theorem polar_eval (v w : Space m K) :
    v ⬝ᵥ J *ᵥ w = ∑ i, v i * w i.swap := by simp only [dotProduct, polar_apply]

variable [Algebra F K]

private theorem change_gram (m : ℕ) (hr : r ^ 2 = algebraMap F K d.val) :
    (changeBasis m r)ᵀ * polarMatrix (Half m) K * changeBasis m r =
      (gram m d).map (algebraMap F K) := by
  ext i j
  rw [← eval_single ((changeBasis m r)ᵀ * polarMatrix (Half m) K * changeBasis m r),
    pull_eval, polar_eval]
  let v : Space m K := Pi.single i 1
  let w : Space m K := Pi.single j 1
  have hv := change_apply r v
  have hw := change_apply r w
  change (∑ k : Index m, (changeBasis m r *ᵥ v) k * (changeBasis m r *ᵥ w) k.swap) =
    algebraMap F K (pairing m d (Pi.single i 1) (Pi.single j 1))
  simp only [Fintype.sum_sum_type, Fintype.sum_option, Sum.swap_inl, Sum.swap_inr,
    hv.1, hv.2.1, hw.1, hw.2.1, (hv.2.2 _).1, (hv.2.2 _).2, (hw.2.2 _).1, (hw.2.2 _).2,
    pairing, map_add, map_mul, map_sub, map_sum, map_ofNat, ← hr, Finset.sum_add_distrib]
  simp only [v, w, Pi.single_apply, apply_ite (algebraMap F K), map_one, map_zero]
  ring

private theorem swap_mul (A : Matrix (Index m) (Index m) K) (i j : Index m) :
    (E * A) i j = A (Equiv.swap L R i) j := by
  simp [mul_apply, middleSwap, ite_mul]

private theorem swap_sq (m : ℕ) (K : Type*) [Field K] : middleSwap m K * middleSwap m K = 1 := by
  ext i j
  rw [swap_mul]
  simp [middleSwap, one_apply]

private theorem swap_change (m : ℕ) (r : K) :
    middleSwap m K * changeBasis m r = changeBasis m (-r) := by
  ext i j
  rw [swap_mul]
  rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;>
    simp [changeBasis, Equiv.swap_apply_def]

private theorem change_sigma (m : ℕ) (r : K) (σ : K ≃ₐ[F] K) :
    (changeBasis m r).map σ = changeBasis m (σ r) := by
  ext i j
  rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;>
    simp [changeBasis, apply_ite σ]

private theorem change_eps (m : ℕ) (r : K) (d : Fˣ) :
    changeBasis m r * (matrix (epsilon m d)).map (algebraMap F K) = changeBasis m (-r) := by
  ext i j
  have he (k : Index m) : matrix (epsilon m d) k j =
      if j = k then (if k = .inr none then -1 else 1) else 0 := by
    by_cases hk : j = k <;> simp [matrix, LinearMap.toMatrix'_apply, epsilon, reflect, hk, eq_comm]
  simp only [mul_apply, map_apply, he, apply_ite (algebraMap F K), map_neg, map_one, map_zero,
    mul_ite, mul_zero, mul_neg, mul_one]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;> simp [changeBasis]

/-! ## Transport of isometries by the equation `A C = C B` and entrywise descent -/

private theorem extend_inj : Function.Injective (fun A : Matrix (Index m) (Index m) F =>
    A.map (algebraMap F K)) := by
  intro A B h
  ext i j
  exact (algebraMap F K).injective (congrFun (congrFun h i) j)

private theorem intertwine (hc : IsUnit C) (g : full m d) :
    sourceMatrix r g * C = C * (matrix g).map (algebraMap F K) :=
  nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hc)

private theorem source_inj (hc : IsUnit C) :
    Function.Injective (sourceMatrix (m := m) (d := d) r) := by
  intro g h he
  have hh := intertwine hc g
  rw [he, intertwine hc] at hh
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  exact LinearMap.toMatrix'.injective (extend_inj (hc.isRegular.left hh.symm))

private theorem source_mul (hc : IsUnit C) (g h : full m d) :
    sourceMatrix r (g * h) = sourceMatrix r g * sourceMatrix r h := by
  apply hc.isRegular.right
  dsimp only
  have hgh : matrix (g * h) = matrix g * matrix h := LinearMap.toMatrix'_comp _ _
  rw [intertwine hc, hgh, Matrix.map_mul, Matrix.mul_assoc (sourceMatrix r g),
      intertwine hc, ← Matrix.mul_assoc (sourceMatrix r g), intertwine hc, Matrix.mul_assoc]

private theorem source_det (hc : IsUnit C) (g : full m d) :
    (sourceMatrix r g).det = algebraMap F K (det m d g).val := by
  have h := congrArg Matrix.det (intertwine hc g)
  rw [det_mul, det_mul, mul_comm] at h
  refine (((isUnit_iff_isUnit_det _).mp hc).isRegular.left h).trans ?_
  change ((algebraMap F K).mapMatrix (matrix g)).det = _
  rw [← RingHom.map_det, matrix, LinearMap.det_toMatrix', ← LinearEquiv.coe_det]
  rfl

private theorem transport (hc : IsUnit C) (hr : r ^ 2 = algebraMap F K d.val)
    (A : Matrix (Index m) (Index m) K) (B : Matrix (Index m) (Index m) F)
    (h : A * C = C * B.map (algebraMap F K)) :
    Aᵀ * J * A = J ↔ Bᵀ * gram m d * B = gram m d := by
  have ht : IsUnit Cᵀ := (isUnit_transpose _).mpr hc
  rw [← ht.isRegular.left.eq_iff, ← hc.isRegular.right.eq_iff,
    ← (extend_inj (m := m) (F := F) (K := K)).eq_iff]
  rw [Matrix.map_mul, Matrix.map_mul, ← change_gram m hr, transpose_map]
  calc
    _ ↔ (A * C)ᵀ * J * (A * C) = Cᵀ * J * C := by simp only [transpose_mul, Matrix.mul_assoc]
    _ ↔ _ := by rw [h]; simp only [transpose_mul, Matrix.mul_assoc]

/-- The transformed Galois conditions are equivalent to ordinary invariance of `B`. -/
private theorem descent_iff (hc : IsUnit C) (hr : r ^ 2 = algebraMap F K d.val)
    {A B : Matrix (Index m) (Index m) K} (h : A * C = C * B) (σ : K ≃ₐ[F] K) :
    ((σ r = r → A.map σ = A) ∧ (σ r = -r → A.map σ = E * A * E)) ↔ B.map σ = B := by
  have hs := congrArg (fun X : Matrix (Index m) (Index m) K => X.map σ) h
  simp only [Matrix.map_mul, change_sigma] at hs
  have hu : IsUnit E := (IsUnit.mul_iff.mp ((swap_sq m K).symm ▸ isUnit_one : IsUnit (E * E))).1
  have pos (hp : σ r = r) : A.map σ = A ↔ B.map σ = B := by
    rw [hp] at hs
    rw [← hc.isRegular.right.eq_iff, hs, h, hc.isRegular.left.eq_iff]
  have neg (hn : σ r = -r) : A.map σ = E * A * E ↔ B.map σ = B := by
    rw [hn, ← swap_change] at hs
    rw [← (hu.mul hc).isRegular.right.eq_iff, hs,
      Matrix.mul_assoc (E * A) E, ← Matrix.mul_assoc E E, swap_sq, Matrix.one_mul,
      Matrix.mul_assoc E A, h, ← Matrix.mul_assoc, (hu.mul hc).isRegular.left.eq_iff]
  constructor
  · intro ha
    have roots : σ r = r ∨ σ r = -r := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [← map_pow, hr, σ.commutes]
    exact roots.elim (fun hp => (pos hp).mp (ha.1 hp)) (fun hn => (neg hn).mp (ha.2 hn))
  · exact fun hb => ⟨fun hp => (pos hp).mpr hb, fun hn => (neg hn).mpr hb⟩

private theorem source_iso (hc : IsUnit C) (hr : r ^ 2 = algebraMap F K d.val) (g : full m d) :
    (sourceMatrix r g)ᵀ * J * sourceMatrix r g = J :=
  (transport hc hr _ _ (intertwine hc g)).mpr (gram_preserved g)

private theorem image [IsGalois F K] (hc : IsUnit C) (hr : r ^ 2 = algebraMap F K d.val)
    (A : Matrix (Index m) (Index m) K) :
    (∃ g : full m d, sourceMatrix r g = A) ↔
      Aᵀ * J * A = J ∧ ∀ σ : K ≃ₐ[F] K,
        (σ r = r → A.map σ = A) ∧ (σ r = -r → A.map σ = E * A * E) := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨source_iso hc hr g, fun σ => (descent_iff hc hr (intertwine hc g) σ).mpr ?_⟩
    ext i j
    exact σ.commutes _
  rintro ⟨ha, hs⟩
  let B := C⁻¹ * (A * C)
  have hb : A * C = C * B := (mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).mp hc)).symm
  have rat (i j : Index m) : ∃ b : F, algebraMap F K b = B i j := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (B i j)).mpr
    intro σ
    exact congrFun (congrFun ((descent_iff hc hr hb σ).mp (hs σ)) i) j
  choose b h using rat
  let D : Matrix (Index m) (Index m) F := Matrix.of b
  have he : D.map (algebraMap F K) = B := Matrix.ext h
  rw [← he] at hb
  have hg := (transport hc hr _ _ hb).mp ha
  have hJ : IsUnit J :=
    (IsUnit.mul_iff.mp (show IsUnit (J * J) by rw [polarMatrix_mul_self]; exact isUnit_one)).1
  have hA : IsUnit A := (IsUnit.mul_iff.mp (ha.symm ▸ hJ : IsUnit (Aᵀ * J * A))).2
  have hD : IsUnit D := by
    have hmap : IsUnit ((algebraMap F K).mapMatrix D) :=
      (IsUnit.mul_iff.mp (hb ▸ hA.mul hc : IsUnit (C * D.map (algebraMap F K)))).2
    rw [isUnit_iff_isUnit_det, ← RingHom.map_det, isUnit_iff_ne_zero] at hmap
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact fun hz => hmap (by rw [hz, map_zero])
  obtain ⟨g, hg'⟩ := realize hD hg
  refine ⟨g, hc.isRegular.right ?_⟩
  dsimp only
  rw [intertwine hc, hg', hb]

/-! ## The common flag and the initial columns -/

private theorem early {k : ℕ} (hk : k ≤ m) {i : Index m} (hi : position m i < k) :
    ∃ j : Fin m, j.val < k ∧ i = .inl (some j) := by
  rcases i with (_|j)|(_|j) <;> simp [position] at hi ⊢ <;> omega

private theorem flag_iff {k : ℕ} (hk : k ≤ m) (v : Space m F) :
    v ∈ flag m F k ↔ ∀ i, k ≤ position m i → v i = 0 := by
  constructor
  · intro h i hi
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,hj,rfl⟩ := hx
      have hn : i ≠ .inl (some j) := by rintro rfl; exact hj.not_ge hi
      simp [hn]
    | zero => rfl
    | add x y _ _ hx hy => simp [hx,hy]
    | smul a x _ hx => simp [hx]
  · intro h
    rw [← expand v]
    apply Submodule.sum_mem
    intro i _
    rcases lt_or_ge (position m i) k with hi | hi
    · obtain ⟨j,hj,rfl⟩ := early hk hi
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)
    · rw [h i hi, zero_smul]
      exact Submodule.zero_mem _

private theorem fixed_early {k : ℕ} (hk : k ≤ m) (r : K) {v : Space m K}
    (hv : ∀ i, k ≤ position m i → v i = 0) : changeBasis m r *ᵥ v = v := by
  have h := change_apply r v
  have hR : v R = 0 := hv _ (Nat.le_succ_of_le hk)
  funext i
  rcases i with (_|i)|(_|i)
  · simp [h.1, hR]
  · exact (h.2.2 i).1
  · simp [h.2.1, hR, hv L hk]
  · exact (h.2.2 i).2

private theorem col_iff (hc : IsUnit C) (g : full m d) {k : ℕ} (hk : k ≤ m)
    (j : Fin m) (hj : j.val < k) :
    g.val (Pi.single (.inl (some j)) 1) ∈ flag m F k ↔
      ∀ i, k ≤ position m i → sourceMatrix r g i (.inl (some j)) = 0 := by
  let a : Index m := .inl (some j)
  have hfix : C *ᵥ Pi.single a 1 = Pi.single a 1 := by
    apply fixed_early hk
    intro i hi
    have hn : i ≠ a := by rintro rfl; exact hj.not_ge hi
    simp [hn]
  let v := (matrix g).col a
  let w := (matrix g).map (algebraMap F K) |>.col a
  have he : (sourceMatrix r g).col a = C *ᵥ w := by
    rw [← mulVec_single_one, ← hfix, mulVec_mulVec, intertwine hc, ← mulVec_mulVec,
      mulVec_single_one]
  have hv : g.val (Pi.single a 1) = v := by
    change g.val.toLinearMap _ = (LinearMap.toMatrix' g.val.toLinearMap).col a
    rw [← mulVec_single_one, LinearMap.toMatrix'_mulVec]
  change g.val (Pi.single a 1) ∈ _ ↔ ∀ i, k ≤ position m i → (sourceMatrix r g).col a i = 0
  rw [hv, flag_iff hk, he]
  have hw (i : Index m) : w i = 0 ↔ v i = 0 := map_eq_zero_iff _ (algebraMap F K).injective
  constructor
  · intro h
    have h' := fun i hi => (hw i).mpr (h i hi)
    rw [fixed_early hk r h']
    exact h'
  · intro h
    have h' := mulVec_injective_of_isUnit hc (fixed_early hk r h)
    rw [h'] at h
    exact fun i hi => (hw i).mp (h i hi)

private theorem borel_iff (hc : IsUnit C) (g : special m d) :
    g ∈ borel m d ↔ ∀ i j, position m j < m → position m j < position m i →
      sourceMatrix r g.val i j = 0 := by
  rw [borel, Subgroup.mem_iInf]
  constructor
  · intro h i j hj hi
    obtain ⟨a,ha,rfl⟩ := early le_rfl hj
    let k : Fin (m+1) := ⟨a.val + 1, Nat.succ_lt_succ ha⟩
    have hg : g.val ∈ (form m d).siegelParabolic (flag m F k.val) := h k
    exact (col_iff hc g.val ha a (Nat.lt_succ_self _)).mp
      (EpsilonHermitianForm.apply_mem_of_mem_siegelParabolic hg
        (Submodule.subset_span ⟨a,Nat.lt_succ_self _,rfl⟩)) i hi
  · intro h k
    apply EpsilonHermitianForm.mem_siegelParabolic_of_le (g := g.val)
    suffices flag m F k.val ≤ (flag m F k.val).comap g.val.val.toLinearMap from
      fun _ hx => this hx
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact (col_iff hc g.val (Nat.le_of_lt_succ k.isLt) j hj).mpr fun i hi =>
      h i _ (lt_of_lt_of_le hj (Nat.le_of_lt_succ k.isLt)) (lt_of_lt_of_le hj hi)

/-! ## Orthogonality supplies the opposite zeros and controls the middle plane -/

private theorem pos_inj (m : ℕ) : Function.Injective (position m) := by
  rintro ((_ | i) | (_ | i)) ((_ | j) | (_ | j)) <;> simp [position, Fin.ext_iff] <;> omega

private theorem mirror (i : Index m) : position m i + position m i.swap = 2*m+1 := by
  rcases i with (_|i)|(_|i) <;> simp [position] <;> omega

private theorem gram_entry (A : Matrix (Index m) (Index m) K) (ha : Aᵀ * J * A = J)
    (i j : Index m) : (∑ k : Index m, A k i * A k.swap j) = if i.swap = j then 1 else 0 := by
  have h := congrArg (fun X : Matrix (Index m) (Index m) K =>
    Pi.single i 1 ⬝ᵥ X *ᵥ Pi.single j 1) ha
  rw [pull_eval, polar_eval, single_one_dotProduct, polar_apply] at h
  simpa only [mulVec_single_one, col_apply, Pi.single_apply] using h

private theorem triangular_det (A : Matrix (Index m) (Index m) K) (ha : Aᵀ * J * A = J)
    (ht : A.BlockTriangular (position m)) : A.det = 1 := by
  have diag (i : Index m) : A i i * A i.swap i.swap = 1 := by
    have h := gram_entry A ha i i.swap
    rw [ite_eq_left rfl, Finset.sum_eq_single i] at h
    · exact h
    · intro k _ hk
      rcases lt_or_gt_of_ne ((pos_inj m).ne hk) with hlt|hlt
      · rw [ht (i := k.swap) (j := i.swap) (by have := mirror i; have := mirror k; omega), mul_zero]
      · rw [ht hlt, zero_mul]
    · simp
  let ord := LinearOrder.lift' (position m) (pos_inj m)
  rw [det_of_isUpperTriangular (M := A) (by exact ht), Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => diag (.inl i)

private theorem source_one (hc : IsUnit C) (d : Fˣ) :
    sourceMatrix r (1 : full m d) = 1 := by
  apply hc.isRegular.right
  dsimp only
  have hm : matrix (1 : full m d) = 1 := LinearMap.toMatrix'_id
  rw [intertwine hc, hm, Matrix.one_mul]
  change C * (algebraMap F K).mapMatrix 1 = C
  rw [map_one, Matrix.mul_one]

private theorem inverse_entry (hc : IsUnit C) (hr : r ^ 2 = algebraMap F K d.val)
    (g : full m d) (i j : Index m) :
    sourceMatrix r g i j = sourceMatrix r g⁻¹ j.swap i.swap := by
  let A := sourceMatrix r g
  let B := sourceMatrix r g⁻¹
  have h : Aᵀ * J = J * B := by
    have hi : A * B = 1 := by unfold A B; rw [← source_mul hc, mul_inv_cancel, source_one hc]
    exact (calc J * B = Aᵀ * J * A * B := congrArg (· * B) (source_iso hc hr g).symm
                _ = Aᵀ * J := by rw [Matrix.mul_assoc, hi, Matrix.mul_one]).symm
  have he := congrArg (fun X : Matrix (Index m) (Index m) K =>
    (X *ᵥ Pi.single i.swap 1) j) h
  have hs : J *ᵥ Pi.single i.swap 1 = Pi.single i 1 := by
    ext k
    rw [polar_apply]
    cases k <;> cases i <;> simp [Pi.single_apply]
  rw [← mulVec_mulVec, ← mulVec_mulVec, hs, polar_apply, mulVec_single_one, mulVec_single_one] at he
  exact he

private theorem source_eps (hc : IsUnit C) (d : Fˣ) : sourceMatrix r (epsilon m d) = E := by
  apply hc.isRegular.right
  dsimp only
  rw [intertwine hc, change_eps, swap_change]

/-- A zero in the first diagonal position of the middle block would make `E * A`
upper triangular. Its determinant would then be both one and minus one. -/
private theorem complete_middle [CharZero K] (A : Matrix (Index m) (Index m) K)
    (ha : Aᵀ * J * A = J) (hd : A.det = 1)
    (he : (E * A)ᵀ * J * (E * A) = J)
    (hz : ∀ i j, position m j < position m i →
      position m j < m ∨ m + 1 < position m i → A i j = 0) :
    A.BlockTriangular (position m) := by
  have outside (i : Fin m) : A (.inr (some i)) L = 0 := by
    apply hz <;> simp [position] <;> omega
  have hm : A L L = 0 ∨ A R L = 0 := by
    have h := gram_entry A ha L L
    simp [Fintype.sum_sum_type, Fintype.sum_option, outside] at h
    apply mul_eq_zero.mp
    apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
    rw [mul_zero, two_mul, mul_comm (A L L)]
    simpa only [mul_comm (A L L)] using h
  rcases hm with h | h
  · have ht : (E * A).BlockTriangular (position m) := by
      intro i j hij
      rw [swap_mul]
      rcases i with (_|i)|(_|i)
      · rw [Equiv.swap_apply_left]
        exact hz _ _ (Nat.lt_succ_of_lt hij) (.inl hij)
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
        exact hz _ _ hij (.inl (lt_trans hij i.isLt))
      · rw [Equiv.swap_apply_right]
        change position m j < m+1 at hij
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hj | hj
        · exact hz _ _ hj (.inl hj)
        · rw [show j = L from pos_inj m hj, h]
      · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
        exact hz _ _ hij (.inr (by simp [position]; omega))
    have hh := triangular_det _ he ht
    have hperm : E * A = A.submatrix (Equiv.swap L R) id := Matrix.ext (swap_mul A)
    rw [hperm, det_permute, Equiv.Perm.sign_swap (by simp), hd] at hh
    simp at hh
    exfalso
    apply (two_ne_zero : (2 : K) ≠ 0)
    rw [← one_add_one_eq_two]
    exact neg_eq_iff_add_eq_zero.mp hh
  · intro i j hij
    by_cases hh : position m j < m ∨ m + 1 < position m i
    · exact hz i j hij hh
    have hi : i = R := pos_inj m (show position m i = m+1 by omega)
    have hj : j = L := pos_inj m (show position m j = m by omega)
    rw [hi,hj,h]

private theorem flag_criterion [CharZero K] (hc : IsUnit C) (hr : r ^ 2 = algebraMap F K d.val)
    (g : special m d) : g ∈ borel m d ↔ (sourceMatrix r g.val).BlockTriangular (position m) := by
  constructor
  · intro hg
    have hd : det m d g.val = 1 := g.property
    have he := source_iso hc hr (epsilon m d * g.val)
    rw [source_mul hc, source_eps hc] at he
    refine complete_middle _ (source_iso hc hr g.val) ?_ he ?_
    · rw [source_det hc, hd, Units.val_one, map_one]
    intro i j hij hj
    rcases hj with h | h
    · exact (borel_iff hc g).mp hg i j h hij
    · rw [inverse_entry hc hr]
      have := mirror i
      have := mirror j
      exact (borel_iff hc g⁻¹).mp ((borel m d).inv_mem hg) j.swap i.swap (by omega) (by omega)
  · exact fun ht => (borel_iff hc g).mpr fun _ _ _ hij => ht hij

end Source
open Source

/-- The split-coordinate representation, its flag criterion and its exact Galois image. -/
theorem sourceStatement : SourceStatement := by
  intro F _ _ m d K _ _ _ r hr
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hr0 : r ≠ 0 := by
    intro hz
    have hn := (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr d.ne_zero
    exact hn (by rw [← hr, hz, zero_pow (by decide : 2 ≠ 0)])
  have hc := unit_change m hr0
  exact ⟨hc, change_gram m hr, source_eps hc d, source_inj hc, source_mul hc,
    source_det hc, flag_criterion hc hr, image hc hr⟩

end Langlands.Endoscopy.EvenOrthogonal
