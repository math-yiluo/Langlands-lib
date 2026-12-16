import Langlands.Endoscopy.Classical.EvenOrthogonalParabolicStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalSource
import Langlands.Endoscopy.Classical.EvenOrthogonalComponentProof
import Langlands.Endoscopy.Classical.EvenOrthogonalGeometry
import Langlands.Endoscopy.Classical.EvenOrthogonalFlagProof
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # The normalizer of the standard torus and Borel in even orthogonal groups -/

noncomputable section
namespace Langlands.Endoscopy.EvenOrthogonal

open EpsilonHermitianForm GroupScheme.OrthogonalMatrix _root_.Matrix
open scoped _root_.Matrix

namespace Pair
variable {m : ℕ} {F K : Type*} [Field F] [Field K] {d : Fˣ}

private lemma borel_mem (g : full m d) : g ∈ standardBorel m d ↔
    g ∈ special m d ∧ ∀ k : Fin (m + 1), g ∈ (form m d).siegelParabolic (flag m F k.val) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, borel, Subgroup.mem_iInf] at hx
    exact ⟨x.property, hx⟩
  · rintro ⟨hg, h⟩
    exact ⟨⟨g, hg⟩, Subgroup.mem_iInf.mpr h, rfl⟩

private lemma flag_mono {j k : ℕ} (hj : j ≤ k) : flag m F j ≤ flag m F k := by
  apply Submodule.span_mono
  rintro _ ⟨i, hi, rfl⟩
  exact ⟨i, lt_of_lt_of_le hi hj, rfl⟩

local notation "B" => form m d

variable (d) in
private lemma symmetric (x y : Space m F) : B x y = B y x := by
  simpa using (form m d).conj_swap y x

/-! ## Elementary isometries and recovery of the common flag -/

variable (d) in
private def shear (u z : Space m F) : Space m F →ₗ[F] Space m F where
  toFun x := x + (2 * B x u) • z - (2 * B x z + 2 * B x u * B z z) • u
  map_add' x y := by
    simp only [map_add_left, mul_add, add_mul, add_smul]
    abel
  map_smul' a x := by
    simp only [map_smul_left, RingHom.id_apply, smul_sub, smul_add, smul_smul]
    congr 3 <;> ring

private lemma shear_iso {u z : Space m F} (hu : B u u = 0) (hz : B z u = 0)
    (x y : Space m F) : B (shear d u z x) (shear d u z y) = B x y := by
  have huz := (B).apply_eq_zero_comm.mp hz
  simp only [shear, LinearMap.coe_mk, AddHom.coe_mk, map_sub_left, map_add_left,
    map_smul_left, map_sub_right, map_add_right, map_smul_right, RingInvo.conj_id_apply,
    hu, hz, huz, symmetric d z y, symmetric d u y]
  ring

variable [CharZero F]

private lemma shear_mem (k : Fin (m + 1)) {u z : Space m F} (hu : u ∈ flag m F k.val)
    (hz : z ∈ (B).orthogonal (flag m F k.val)) :
    ∃ b ∈ standardBorel m d, ∀ x, b.val x = shear d u z (shear d u z x) := by
  have iso := fun j : Fin (m + 1) =>
    ((flagStatement F m d).1 j.val (Nat.le_of_lt_succ j.isLt)).2.1
  let e : full m d := ofLinearMap (form_nondegenerate m d) (shear d u z)
    (shear_iso (iso k _ hu _ hu) (hz _ hu))
  -- Squaring puts the isometry in SO without any choice of basis.
  refine ⟨e * e, (borel_mem _).mpr ⟨?_, ?_⟩, fun _ => rfl⟩
  · rw [special, MonoidHom.mem_ker, map_mul]
    apply Units.ext
    rcases det_eq_one_or_neg_one e with h|h <;> simp [h]
  · intro j
    suffices e ∈ (B).siegelParabolic (flag m F j.val) from Subgroup.mul_mem _ this this
    apply mem_siegelParabolic_of_le
    intro x hx
    have hxu : B x u = 0 := by
      rcases le_total j.val k.val with hj|hj
      · exact iso k x (flag_mono hj hx) u hu
      · exact iso j x hx u (flag_mono hj hu)
    change shear d u z x ∈ _
    simp only [shear, LinearMap.coe_mk, AddHom.coe_mk, hxu, mul_zero, zero_smul,
      zero_mul, add_zero]
    rcases le_total j.val k.val with hj|hj
    · rw [((B).apply_eq_zero_comm).mp (hz x (flag_mono hj hx)), mul_zero, zero_smul, sub_zero]
      exact hx
    · exact Submodule.sub_mem _ hx (Submodule.smul_mem _ _ (flag_mono hj hu))

omit [CharZero F] in
private lemma shear_sq {u z : Space m F} (hu : B u u = 0) (hz : B z u = 0)
    (x : Space m F) : shear d u z (shear d u z x) =
      x + (4 * B x u) • z - (4 * B x z + 8 * B x u * B z z) • u := by
  have huz := (B).apply_eq_zero_comm.mp hz
  funext i
  simp only [shear, LinearMap.coe_mk, AddHom.coe_mk, map_sub_left, map_add_left,
    map_smul_left, hu, hz, huz, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma flag_unique (k : Fin (m + 1)) (W : Submodule F (Space m F))
    (hd : Module.finrank F W = Module.finrank F (flag m F k.val))
    (hi : (B).IsTotallyIsotropic W)
    (hs : ∀ b ∈ standardBorel m d, ∀ x ∈ W, b.val x ∈ W) : W = flag m F k.val := by
  let U := flag m F k.val
  have hiU : (B).IsTotallyIsotropic U :=
    ((flagStatement F m d).1 k.val (Nat.le_of_lt_succ k.isLt)).2.1
  by_cases h : U ≤ W
  · exact (Submodule.eq_of_le_of_finrank_eq h hd.symm).symm
  obtain ⟨u, hu, hn⟩ := show ∃ u ∈ U, u ∉ W by
    by_contra! h'
    exact h (fun {_} hu => h' _ hu)
  have ht (x : Space m F) (hx : x ∈ W) (z : Space m F) (hz : z ∈ (B).orthogonal U) :
      x + (4 * B x u) • z - (4 * B x z + 8 * B x u * B z z) • u ∈ W := by
    obtain ⟨b, hb, he⟩ := shear_mem k hu hz
    rw [← shear_sq (hiU _ hu _ hu) (hz _ hu), ← he]
    exact hs b hb x hx
  apply Submodule.eq_of_le_of_finrank_eq _ hd
  intro x hx
  -- The trace coordinate tests the quadratic term in the shear.
  have hxu : B x u = 0 := by
    let z : Space m F := Pi.single (.inl none) 1
    have hz : z ∈ (B).orthogonal U := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨i, _, rfl⟩ := hy
        change pairing m d z _ = 0
        simp [pairing, z]
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add_right, ha, hb, add_zero]
      | smul _ _ _ ha => rw [map_smul_right, ha, zero_mul]
    have hz2 : B z z = 2 := by change pairing m d z z = 2; simp [pairing, z]
    have eq := hi x hx _ (ht x hx z hz)
    rw [map_sub_right, map_add_right, map_smul_right, map_smul_right,
      RingInvo.conj_id_apply, RingInvo.conj_id_apply, hi x hx x hx, hz2] at eq
    have ez : B x u ^ 2 = 0 := by linear_combination -eq / 16
    exact sq_eq_zero_iff.mp ez
  -- Only a multiple of the missing vector u can remain in the difference.
  suffices x ∈ (B).orthogonal ((B).orthogonal U) by
    rwa [orthogonal_orthogonal (form_nondegenerate m d)] at this
  intro z hz
  by_contra hnz
  have hm := ht x hx z hz
  simp only [hxu, mul_zero, zero_smul, add_zero, zero_mul] at hm
  apply hn
  apply (W.smul_mem_iff (mul_ne_zero (by norm_num : (4 : F) ≠ 0) hnz)).mp
  simpa only [sub_sub_cancel] using W.sub_mem hx hm

private lemma normal_borel {g : full m d}
    (hg : g ∈ Subgroup.normalizer (standardBorel m d : Set (full m d)))
    (hdet : g ∈ special m d) : g ∈ standardBorel m d := by
  refine (borel_mem _).mpr ⟨hdet, fun k => ?_⟩
  apply flag_unique k _ (LinearEquiv.finrank_map_eq g.val _)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (g.property x y).trans (((flagStatement F m d).1 k.val
      (Nat.le_of_lt_succ k.isLt)).2.1 _ hx _ hy)
  · rintro b hb _ ⟨x, hx, rfl⟩
    have hconj := (Subgroup.mem_normalizer_iff''.mp hg b).mp hb
    refine ⟨_, apply_mem_of_mem_siegelParabolic (((borel_mem _).mp hconj).2 k) hx, ?_⟩
    simp only [LinearEquiv.coe_coe, isometryGroup_coe_mul_apply, isometryGroup_coe_inv_apply]

/-! ## Reversing the order in split coordinates -/

section Reversal
omit [CharZero F]

private def reverseAxes (x : Space m F) : Space m F
  | .inl none => x (.inl none)
  | .inr none => -x (.inr none)
  | .inl (some i) => x (.inr (some i))
  | .inr (some i) => x (.inl (some i))

private lemma reverse_twice (x : Space m F) : reverseAxes (reverseAxes x) = x := by
  funext i
  rcases i with (_|i)|(_|i) <;> simp [reverseAxes]

private def reversal (m : ℕ) (d : Fˣ) : full m d :=
  ⟨{ toFun := reverseAxes
     invFun := reverseAxes
     left_inv := reverse_twice
     right_inv := reverse_twice
     map_add' := by
       intro x y
       funext i
       rcases i with (_|i)|(_|i) <;> simp [reverseAxes, add_comm]
     map_smul' := by
       intro a x
       funext i
       rcases i with (_|i)|(_|i) <;> simp [reverseAxes] }, by
    intro x y
    change pairing m d (reverseAxes x) (reverseAxes y) = pairing m d x y
    simp [pairing, reverseAxes, add_comm]⟩

local notation "w" => reversal m d

private lemma reverse_flag (k : ℕ) :
    (flag m F k).map (w).val.toLinearMap = oppositeFlag m F k := by
  have he (i : Fin m) : (w).val.toLinearMap (Pi.single (.inl (some i)) 1) =
      Pi.single (.inr (some i)) 1 := by
    funext j
    change reverseAxes _ j = _
    rcases j with (_|j)|(_|j) <;> simp [reverseAxes, Pi.single_apply]
  rw [flag, Submodule.map_span, oppositeFlag]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, he i⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, he i⟩

private lemma reverse_special {g : full m d} (hg : g ∈ special m d) :
    w * g * w ∈ special m d := by
  have hw : (w)⁻¹ = w := inv_eq_of_mul_eq_one_right (Subtype.ext (LinearEquiv.ext reverse_twice))
  simpa only [hw] using (inferInstance : (special m d).Normal).conj_mem g hg w

private lemma reverse_torus (g : full m d) : g ∈ standardTorus m d ↔
    g ∈ standardBorel m d ∧ w * g * w ∈ standardBorel m d := by
  have hw : w * w = 1 := Subtype.ext (LinearEquiv.ext reverse_twice)
  have hmem (k : ℕ) : w * g * w ∈ (B).siegelParabolic (flag m F k) ↔
      g ∈ (B).siegelParabolic (oppositeFlag m F k) := by
    rw [mem_siegelParabolic_iff, map_isometryGroup_mul, reverse_flag, map_isometryGroup_mul,
      mem_siegelParabolic_iff]
    constructor
    · intro h
      apply_fun fun X => Submodule.map (w).val.toLinearMap X at h
      rw [← map_isometryGroup_mul, hw, reverse_flag] at h
      rw [show (1 : full m d).val.toLinearMap = LinearMap.id from rfl, Submodule.map_id] at h
      exact h
    · intro h
      rw [h, ← reverse_flag, ← map_isometryGroup_mul, hw]
      exact Submodule.map_id _
  rw [standardTorus, Subgroup.mem_inf, Subgroup.mem_iInf]
  refine and_congr_right fun hb => ?_
  rw [borel_mem]
  have hd := reverse_special ((borel_mem _).mp hb).1
  simp only [hd, true_and, hmem]

local notation "J" => polarMatrix (Half m) K

private lemma polar_entry (i j : Index m) : J i j = if i.swap = j then 1 else 0 := by
  cases i <;> cases j <;> simp [polarMatrix, one_apply]

private lemma polar_left (A : Matrix (Index m) (Index m) K) (i j : Index m) :
    (J * A) i j = A i.swap j := by simp [mul_apply, polar_entry, ite_mul]

private lemma polar_right (A : Matrix (Index m) (Index m) K) (i j : Index m) :
    (A * J) i j = A i j.swap := by
  have he (k : Index m) : J k j = if k = j.swap then 1 else 0 := by
    rw [← polarMatrix_transpose, transpose_apply, polar_entry]
    simp only [eq_comm]
  simp [mul_apply, he, mul_ite]

variable [Algebra F K] {r : K}

private lemma reverse_source (hc : IsUnit (changeBasis m r)) : sourceMatrix r w = J := by
  apply hc.isRegular.right
  dsimp only
  rw [sourceMatrix, nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp hc)]
  ext i j
  rw [polar_left, mul_apply]
  have he (k : Index m) : matrix w k j =
      if k = (match j with | .inl none => .inl none | .inr none => .inr none | _ => j.swap)
      then (if j = .inr none then -1 else 1) else 0 := by
    rw [matrix, LinearMap.toMatrix'_apply]
    change reverseAxes _ k = _
    rcases k with (_|k)|(_|k) <;> rcases j with (_|j)|(_|j) <;>
      simp [reverseAxes, Pi.single_apply]
  simp only [map_apply, he, apply_ite (algebraMap F K), map_neg, map_one, map_zero,
    mul_ite, mul_zero, mul_neg, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;> simp [changeBasis]

end Reversal

local notation "J" => polarMatrix (Half m) K
local notation "w" => reversal m d

private lemma pos_injective (m : ℕ) : Function.Injective (position m) := by
  rintro ((_ | i) | (_ | i)) ((_ | j) | (_ | j)) <;> simp [position, Fin.ext_iff] <;> omega

private lemma mirror (i : Index m) : position m i + position m i.swap = 2 * m + 1 := by
  rcases i with (_|i)|(_|i) <;> simp [position] <;> omega

private lemma eq_diag {A : Matrix (Index m) (Index m) K}
    (ha : ∀ i j, i ≠ j → A i j = 0) : A = diagonal A.diag := by
  ext i j
  by_cases h : i = j <;> simp [h, ha]

private lemma diag_det {A : Matrix (Index m) (Index m) K} (hi : Aᵀ * J * A = J)
    (ha : ∀ i j, i ≠ j → A i j = 0) : A.det = 1 := by
  rw [eq_diag ha, diagonal_transpose] at hi
  rw [eq_diag ha, det_diagonal, Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  have he := congrArg (fun M : Matrix (Index m) (Index m) K => M (.inl i) (.inr i)) hi
  simpa only [mul_diagonal, diagonal_mul, polar_entry, Sum.swap_inl, ite_true, mul_one] using he

variable [Algebra F K] {r : K}

section Galois
variable [IsGalois F K]

private lemma borel_split (hr : r ^ 2 = algebraMap F K d.val) (g : full m d) :
    g ∈ standardBorel m d ↔
      g ∈ special m d ∧ (sourceMatrix r g).BlockTriangular (position m) := by
  have h := (sourceStatement F m d K r hr).2.2.2.2.2.2.1
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x.property, (h x).mp hx⟩
  · rintro ⟨hg, ht⟩
    exact ⟨⟨g, hg⟩, (h ⟨g, hg⟩).mpr ht, rfl⟩

private lemma torus_galois (hr : r ^ 2 = algebraMap F K d.val) (g : full m d) :
    g ∈ standardTorus m d ↔ ∀ i j, i ≠ j → sourceMatrix r g i j = 0 := by
  obtain ⟨hc, _, _, _, hm, hd, _, hi⟩ := sourceStatement F m d K r hr
  rw [reverse_torus, borel_split hr, borel_split hr, hm, hm, reverse_source hc]
  constructor
  · rintro ⟨⟨_, ht⟩, _, ht'⟩ i j hij
    rcases lt_or_gt_of_ne ((pos_injective m).ne hij) with h|h
    · have he := ht' (i := i.swap) (j := j.swap) (by have := mirror i; have := mirror j; omega)
      simpa only [polar_right, polar_left, Sum.swap_swap] using he
    · exact ht h
  · intro ha
    have hs : g ∈ special m d := by
      have he := diag_det (((hi _).mp ⟨g, rfl⟩).1) ha
      rw [hd, ← map_one (algebraMap F K)] at he
      exact Units.ext ((algebraMap F K).injective he)
    refine ⟨⟨hs, ?_⟩, reverse_special hs, ?_⟩
    · intro i j hij
      exact ha i j (by rintro rfl; exact lt_irrefl _ hij)
    · intro i j hij
      rw [polar_right, polar_left]
      apply ha
      intro he
      have he' : i = j := by simpa using congrArg Sum.swap he
      exact hij.ne (congrArg (position m) he'.symm)

end Galois

/-! ## Passage to an arbitrary extension containing the two roots -/

omit [CharZero F] in
private lemma source_map {L : Type*} [Field L] [Algebra F L] {s : L}
    (f : L →ₐ[F] K) (hc : IsUnit (changeBasis m s)) (g : full m d) :
    (sourceMatrix s g).map f = sourceMatrix (f s) g := by
  have hC : (changeBasis m s).map f = changeBasis m (f s) := by
    ext i j
    rcases i with (_|i)|(_|i) <;> rcases j with (_|j)|(_|j) <;>
      simp [changeBasis, apply_ite f]
  have hI : ((changeBasis m s)⁻¹).map f = (changeBasis m (f s))⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← hC, ← Matrix.map_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp hc),
      Matrix.map_one _ (map_zero f) (map_one f)]
  have hA : ((matrix g).map (algebraMap F L)).map f = (matrix g).map (algebraMap F K) := by
    ext i j
    exact f.commutes _
  rw [sourceMatrix, sourceMatrix, Matrix.map_mul, Matrix.map_mul, hC, hI, hA]

open Polynomial in
private lemma torus_split (hr : r ^ 2 = algebraMap F K d.val) (g : full m d) :
    g ∈ standardTorus m d ↔ ∀ i j, i ≠ j → sourceMatrix r g i j = 0 := by
  let p : Polynomial F := X ^ 2 - C d.val
  have hp : (p.map (algebraMap F K)).Splits := by
    have he : p.map (algebraMap F K) = (X - C r) * (X - C (-r)) := by
      simp only [p, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ← hr,
        map_pow, map_neg]
      ring
    rw [he]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  let L := IntermediateField.adjoin F (p.rootSet K)
  let : p.IsSplittingField F L := IntermediateField.adjoin_rootSet_isSplittingField hp
  let : IsGalois F L := IsGalois.of_separable_splitting_field
    (p := p) (separable_X_pow_sub_C d.val (by norm_num) d.ne_zero)
  have hmem : r ∈ p.rootSet K := by
    rw [Polynomial.mem_rootSet]
    exact ⟨X_pow_sub_C_ne_zero (by decide) _, by simp [p, hr]⟩
  let s : L := ⟨r, IntermediateField.subset_adjoin F (p.rootSet K) hmem⟩
  have hs : s ^ 2 = algebraMap F L d.val := Subtype.ext hr
  have he : (sourceMatrix s g).map L.val = sourceMatrix r g :=
    source_map L.val (sourceStatement F m d L s hs).1 g
  rw [torus_galois hs, ← he]
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
  exact (map_eq_zero_iff L.val L.val.injective).symm

/-! ## Centralization in the upper triangular group -/

private lemma diagonal_ne_zero {A : Matrix (Index m) (Index m) K}
    (ht : A.BlockTriangular (position m)) (hd : A.det ≠ 0) : ∀ i, A i i ≠ 0 := by
  let ord := LinearOrder.lift' (position m) (pos_injective m)
  exact (IsUpperTriangular.det_ne_zero_iff (M := A) (by exact ht)).mp hd

private lemma triangular_commutes {A D E : Matrix (Index m) (Index m) K}
    (ht : A.BlockTriangular (position m)) (hd : A.det ≠ 0)
    (hD : ∀ i j, i ≠ j → D i j = 0) (hE : ∀ i j, i ≠ j → E i j = 0)
    (he : A * D = E * A) : A * D = D * A := by
  have hn := diagonal_ne_zero ht hd
  rw [eq_diag hD, eq_diag hE] at he
  have hh : D.diag = E.diag := by
    funext i
    have h := congrArg (fun X : Matrix (Index m) (Index m) K => X i i) he
    simp only [mul_diagonal, diagonal_mul] at h
    exact mul_left_cancel₀ (hn i) (h.trans (mul_comm _ _))
  rw [eq_diag hD, he, hh]

variable [IsGalois F K]

private lemma centralizes (hr : r ^ 2 = algebraMap F K d.val) {g : full m d}
    (hg : g ∈ pairNormalizer m d) (hs : g ∈ special m d)
    {t : full m d} (ht : t ∈ standardTorus m d) :
    sourceMatrix r g * sourceMatrix r t = sourceMatrix r t * sourceMatrix r g := by
  obtain ⟨_, _, _, _, hm, hd, _⟩ := sourceStatement F m d K r hr
  have hb := ((borel_split hr g).mp (normal_borel hg.2 hs)).2
  have hconj := (Subgroup.mem_normalizer_iff.mp hg.1 t).mp ht
  apply triangular_commutes hb _ ((torus_galois hr _).mp ht) ((torus_galois hr _).mp hconj)
  · rw [← hm, ← hm, inv_mul_cancel_right]
  · rw [hd]
    exact (map_ne_zero_iff _ (algebraMap F K).injective).mpr (Units.ne_zero _)

/-! ## Independent signs on the hyperbolic pairs, including the middle pair -/

private def pairIndex : Index m → Half m := Sum.elim id id

private def signAt (K : Type*) [Field K] (k : Half m) (i : Index m) : K :=
  if pairIndex i = k then -1 else 1

private lemma sign_orthogonal (k : Half m) :
    (diagonal (signAt K k))ᵀ * J * diagonal (signAt K k) = J := by
  rw [diagonal_transpose]
  ext i j
  rw [mul_diagonal, diagonal_mul, polar_entry]
  by_cases h : i.swap = j
  · subst j
    have he : pairIndex i.swap = pairIndex i := by cases i <;> rfl
    simp only [ite_true, mul_one, signAt, he]
    split <;> simp
  · simp [h]

local notation "σ₀" => Equiv.swap (Sum.inl (none : Half m)) (Sum.inr (none : Half m))
local notation "E₀" => middleSwap m K

private lemma sign_swap (k : Half m) :
    E₀ * diagonal (signAt K k) * E₀ = diagonal (signAt K k) := by
  have hc : E₀ * diagonal (signAt K k) = diagonal (signAt K k) * E₀ := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    by_cases h : σ₀ i = j
    · subst j
      have he : pairIndex (σ₀ i) = pairIndex i := by
        rcases i with (_|i)|(_|i) <;> simp [Equiv.swap_apply_def, pairIndex]
      simp [middleSwap, signAt, he]
    · simp [middleSwap, h]
  have he : E₀ * E₀ = 1 := by
    ext i j
    simp only [mul_apply, middleSwap, of_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Equiv.swap_apply_self, one_apply]
  rw [hc, Matrix.mul_assoc, he, Matrix.mul_one]

private lemma realize_sign (hr : r ^ 2 = algebraMap F K d.val) (k : Half m) :
    ∃ t ∈ standardTorus m d, sourceMatrix r t = diagonal (signAt K k) := by
  have hi := (sourceStatement F m d K r hr).2.2.2.2.2.2.2
  have he (σ : K ≃ₐ[F] K) : (diagonal (signAt K k)).map σ = diagonal (signAt K k) := by
    ext i j
    simp [diagonal_apply, signAt, apply_ite σ]
  obtain ⟨t, ht⟩ := (hi _).mpr ⟨sign_orthogonal k,
    fun σ => ⟨fun _ => he σ, fun _ => (he σ).trans (sign_swap k).symm⟩⟩
  exact ⟨t, (torus_galois hr t).mpr (by rw [ht]; exact fun i j hij => diagonal_apply_ne _ hij), ht⟩

private lemma signs_separate (hr : r ^ 2 = algebraMap F K d.val) {g : full m d}
    (hg : g ∈ pairNormalizer m d) (hs : g ∈ special m d)
    (i j : Index m) (hij : pairIndex i ≠ pairIndex j) : sourceMatrix r g i j = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨t, ht, he⟩ := realize_sign (m := m) hr (pairIndex i)
  have h := centralizes hr hg hs ht
  rw [he] at h
  have eq := congrArg (fun X : Matrix (Index m) (Index m) K => X i j) h
  simp only [mul_diagonal, diagonal_mul, signAt, ite_eq_right hij.symm, ite_true, mul_one,
    neg_one_mul] at eq
  linear_combination eq / 2

private lemma block_diagonal [CharZero K] (A : Matrix (Index m) (Index m) K)
    (ht : A.BlockTriangular (position m)) (hd : A.det ≠ 0) (hi : Aᵀ * J * A = J)
    (hz : ∀ i j, pairIndex i ≠ pairIndex j → A i j = 0) :
    ∀ i j, i ≠ j → A i j = 0 := by
  have hn := diagonal_ne_zero ht hd
  -- The second column in each pair is isotropic and has nonzero diagonal entry.
  have hu (k : Half m) : A (.inl k) (.inr k) = 0 := by
    have eq := congrArg (fun X : Matrix (Index m) (Index m) K => X (.inr k) (.inr k)) hi
    rw [Matrix.mul_apply] at eq
    simp only [polar_right, transpose_apply, Fintype.sum_sum_type,
      Sum.swap_inl, Sum.swap_inr, polar_entry, reduceCtorEq, ite_false] at eq
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single k] at eq
    · apply mul_left_cancel₀ (hn (.inr k))
      linear_combination eq / 2
    · intro i _ hik
      rw [hz (.inl i) (.inr k) hik, zero_mul, mul_zero, add_zero]
    · simp
  intro i j hij
  by_cases h : pairIndex i = pairIndex j
  · rcases i with i|i <;> rcases j with j|j <;> change i = j at h <;> subst j
    · exact False.elim (hij rfl)
    · exact hu i
    · apply ht
      cases i <;> simp [position]
      omega
    · exact False.elim (hij rfl)
  · exact hz i j h

private lemma special_pair {g : full m d} (hg : g ∈ pairNormalizer m d)
    (hs : g ∈ special m d) : g ∈ standardTorus m d := by
  let L := AlgebraicClosure F
  obtain ⟨s, hsq⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F L d.val) (by decide : 0 < 2)
  obtain ⟨_, _, _, _, _, hd, _, hi⟩ := sourceStatement F m d L s hsq
  apply (torus_galois hsq g).mpr
  apply block_diagonal _ (((borel_split hsq g).mp (normal_borel hg.2 hs)).2) _
    (((hi _).mp ⟨g, rfl⟩).1) (signs_separate hsq hg hs)
  rw [hd]
  exact (map_ne_zero_iff _ (algebraMap F L).injective).mpr (Units.ne_zero _)

/-! ## The two determinant fibres -/

private lemma epsilon_pair (m : ℕ) (d : Fˣ) : epsilon m d ∈ pairNormalizer m d := by
  have hb : epsilon m d ∈ Subgroup.normalizer (standardBorel m d : Set (full m d)) := by
    have he : standardBorel m d = special m d ⊓
        ⨅ k : Fin (m + 1), (form m d).siegelParabolic (flag m F k.val) := by
      ext g
      rw [borel_mem, Subgroup.mem_inf, Subgroup.mem_iInf]
    rw [he]
    apply Subgroup.inf_normalizer_le_normalizer_inf
    constructor
    · rw [Subgroup.normalizer_eq_top]
      exact Subgroup.mem_top _
    · apply Subgroup.le_normalizer
      exact Subgroup.mem_iInf.mpr fun k =>
        ((flagStatement F m d).1 k.val (Nat.le_of_lt_succ k.isLt)).2.2
  refine ⟨Subgroup.inf_normalizer_le_normalizer_inf ⟨hb, Subgroup.le_normalizer ?_⟩, hb⟩
  apply Subgroup.mem_iInf.mpr
  intro k
  apply mem_siegelParabolic_of_le
  intro x hx
  suffices (epsilon m d).val x = x by rwa [this]
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, _, rfl⟩ := hy
    funext j
    by_cases hj : j = .inr none <;> simp [epsilon, reflect, hj]
  | zero => exact map_zero _
  | add _ _ _ _ ha hb => rw [map_add, ha, hb]
  | smul _ _ _ ha => rw [map_smul, ha]

private lemma pair_components (m : ℕ) (d : Fˣ) :
    TwoComponents (pairNormalizer m d) (standardTorus m d) := by
  have he := epsilon_pair m d
  have le : standardTorus m d ≤ pairNormalizer m d := fun _ h =>
    ⟨Subgroup.le_normalizer h, Subgroup.le_normalizer h.1⟩
  refine ⟨le_antisymm (fun _ h => special_pair h.1 h.2)
    (le_inf le fun g h => ((borel_mem g).mp h.1).1), he, fun g => ?_⟩
  constructor
  · intro hg
    by_cases hs : g ∈ special m d
    · exact .inl (special_pair hg hs)
    obtain ⟨h, rfl⟩ := (det_neg_one_iff g).mp ((notMem_special_iff g).mp hs)
    exact .inr ⟨h.val, special_pair ((Subgroup.mul_mem_cancel_right _ he).mp hg) h.property, rfl⟩
  · rintro (h|⟨h, hh, rfl⟩)
    · exact le h
    · exact Subgroup.mul_mem _ (le hh) he

end Pair

/-- The pair normalizer is the union of the standard torus and its reflection coset.
Over every extension splitting the middle plane, the torus is detected by diagonality. -/
theorem pairNormalizerStatement : PairNormalizerStatement := by
  intro F _ _ m d
  exact ⟨Pair.pair_components m d, fun _ _ _ _ hr g => Pair.torus_split hr g⟩

end Langlands.Endoscopy.EvenOrthogonal
