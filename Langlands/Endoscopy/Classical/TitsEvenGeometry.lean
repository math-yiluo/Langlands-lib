import Langlands.Endoscopy.Classical.TitsEven
import Langlands.Endoscopy.Classical.TitsBCClassificationProof
import Langlands.Endoscopy.Classical.TitsRootActionProof
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof
import Langlands.Endoscopy.Classical.EvenOrthogonalStandardFlagProof

/-! # Rational representatives and Levi centralizers for even special orthogonal groups -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalTits.Even

open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel hiding Coord turn
open SelfDualBlocks
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints _root_.Matrix

universe u v

namespace Geometry

attribute [local implicit_reducible] Kind.dim SplitBC.size

variable {m n : ℕ}

abbrev I (n : ℕ) := Coord .even n
abbrev MatGL (n : ℕ) (R : Type*) [Field R] := GeneralLinear (SplitBC.size .sp n) R

theorem halves (j : I n) : (∃ i : Fin n, j = left .even i) ∨
    (∃ i : Fin n, j = (left .even i).rev) := by
  rcases coord_cases _ j with h | ⟨_, h⟩ | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr h
  · have hj := j.isLt
    rw [Fin.val_rev] at h'
    simp only [Kind.dim] at hj h'
    omega

def loc : Fin n × Bool → I n
  | (i, false) => left .even i
  | (i, true) => (left .even i).rev

def pairsEquiv (n : ℕ) : Fin n × Bool ≃ I n := by
  refine Equiv.ofBijective loc ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩)
  · intro i
    rcases halves i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨(j, false), rfl⟩
    · exact ⟨(j, true), rfl⟩
  · simp [I, Coord, Kind.dim, Fintype.card_prod, mul_comm]

abbrev perm (a : Signed n) : Equiv.Perm (I n) :=
  BC.Transporter.perm (k := .even) (by decide) a

theorem sign_perm (a : Signed n) : Equiv.Perm.sign (perm a) = (-1) ^ a.flips.card := by
  let s : Fin n → Equiv.Perm Bool := fun i => if a.flip i then Equiv.swap false true else 1
  let P : Equiv.Perm (Fin n × Bool) :=
    Equiv.prodCongrLeft (fun _ : Bool => a.perm) * Equiv.prodCongrRight s
  have h : Equiv.Perm.sign P = Equiv.Perm.sign (perm a) := by
    apply Equiv.Perm.sign_eq_sign_of_equiv _ _ (pairsEquiv n)
    rintro ⟨i, t⟩
    change loc (a.perm i, s i t) = row .even a (loc (i, t))
    cases t <;> cases hi : a.flip i <;>
      simp [s, hi, loc, row_left, row_rev_left .even (by decide)]
  rw [← h]
  unfold P
  rw [map_mul, Equiv.Perm.sign_prodCongrLeft, Equiv.Perm.sign_prodCongrRight,
    Fintype.prod_bool, Int.units_mul_self, one_mul]
  have he (i : Fin n) : Equiv.Perm.sign (s i) = if a.flip i then -1 else 1 := by
    unfold s; split <;> simp [Equiv.Perm.sign_swap (show false ≠ true by decide)]
  simp only [he, ← Finset.prod_filter, Finset.prod_const, Signed.flips]

theorem perm_rev (a : Signed n) (j : I n) : perm a j.rev = (perm a j).rev := by
  change row .even a j.rev = (row .even a j).rev
  rcases halves j with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp only [Fin.rev_rev, row_rev_left .even (by decide), row_left] <;> split <;> simp

variable {R : Type*} [Field R]

def SplitSO (g : MatGL (m + 1) R) : Prop :=
  SelfDualBlocks.twist (splitGram m) g = g ∧ g ∈ GeneralLinear.determinant.ker

theorem monomial_so (P : Equiv.Perm (I (m + 1))) (c : I (m + 1) → Rˣ)
    (hp : ∀ i, P i.rev = (P i).rev) (hs : Equiv.Perm.sign P = 1)
    (hc : ∀ i, (c i.rev : R) * c i = 1) : SplitSO (m := m) (monomial P c) := by
  refine ⟨twist_monomial _ _ _ _ hp (fun i => by simpa using hc i), ?_⟩
  rw [MonoidHom.mem_ker]
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply, det_monomial, hs]
  have eq : ∏ i, (c i : R) = 1 := by
    rw [← Equiv.prod_comp (pairsEquiv (m + 1)), Fintype.prod_prod_type]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Fintype.prod_bool]
    exact hc (left .even i)
  simp
  exact eq

variable (R) [CharZero R]

def liftGL (a : Signed n) : MatGL n R := monomial (perm a) (BC.Transporter.scalar R .even a)

theorem lift_val (a : Signed n) : (liftGL R a).val = matrix .even R a := by
  ext i j
  rw [liftGL, monomial_apply, matrix]
  change (if i = row .even a j then coeff .even R a j else 0) = _
  simp only [eq_comm]

theorem lift_so (a : Signed (m + 1)) (he : Even a.flips.card) : SplitSO (liftGL R a) := by
  apply monomial_so _ _ (perm_rev a) ((sign_perm a).trans he.neg_one_pow)
  intro j
  change coeff .even R a j.rev * coeff .even R a j = 1
  rcases halves j with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    simp [coeff_rev_left .even R (by decide), coeff_left, BC.Transporter.leading_ne (k := .even) R a i]

omit [CharZero R] in
def diag (x : Lattice n) (t : Rˣ) : MatGL n R :=
  monomial (Equiv.refl _) (fun j => t ^ exponent .even x j)

omit [CharZero R] in
theorem diag_val (x : Lattice n) (t : Rˣ) : (diag R x t).val = torus .even R x t := by
  ext i j
  by_cases h : i = j <;> simp [h, diag, monomial_apply, torus, Units.val_zpow_eq_zpow_val]

omit [CharZero R] in
theorem diag_so (x : Lattice (m + 1)) (t : Rˣ) : SplitSO (diag R x t) := by
  apply monomial_so (Equiv.refl _) _ (fun _ => rfl) Equiv.Perm.sign_refl
  intro j
  have h : exponent .even x j.rev = -exponent .even x j := by
    rcases halves j with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      simp [exponent_rev_left .even (by decide), exponent_left]
  rw [h, zpow_neg, ← Units.val_mul, inv_mul_cancel, Units.val_one]

section BaseChange

variable {F : Type u} [Field F] [CharZero F] {K : Type v} [Field K] [CharZero K]
  [Algebra F K] {d : Fˣ} {r : K}

abbrev bc (K : Type v) [Field K] [Algebra F K] : MatGL n F →* MatGL n K :=
  Matrix.GeneralLinearGroup.map (algebraMap F K)

abbrev unitMap (K : Type v) [Field K] [Algebra F K] : Fˣ →* Kˣ :=
  Units.map (algebraMap F K).toMonoidHom

omit [CharZero F] [CharZero K] in
theorem bc_inj : Function.Injective (bc (F := F) (n := n) K) := by
  intro a b h
  exact Units.ext (Matrix.map_injective (algebraMap F K).injective (congrArg Units.val h))

theorem bc_wing (z : F) (hz : z ≠ 0) : bc K (wingBasis m z hz) =
    wingBasis m (algebraMap F K z) ((map_ne_zero_iff _ (algebraMap F K).injective).mpr hz) := by
  apply Units.ext
  ext i j
  change algebraMap F K ((wingBasis m z hz).val i j) = _
  simp [wingBasis_apply, wingMap_apply, Pi.single_apply, map_ofNat, apply_ite (algebraMap F K)]

theorem bc_lift (a : Signed n) : bc K (liftGL F a) = liftGL K a := by
  apply Units.ext
  change (liftGL F a).val.map (algebraMap F K) = _
  rw [lift_val, lift_val]
  ext i j
  simp [matrix, coeff, leading, apply_ite (algebraMap F K), apply_dite (algebraMap F K)]

omit [CharZero F] [CharZero K] in
theorem bc_diag (x : Lattice n) (t : Fˣ) : bc K (diag F x t) = diag K x (unitMap K t) := by
  apply Units.ext
  change (diag F x t).val.map (algebraMap F K) = _
  rw [diag_val, diag_val]
  ext i j
  by_cases h : i = j <;> simp [torus, h, map_zpow₀, unitMap]

theorem bc_gram : bc K (gramUnit m d) = gramUnit m (unitMap K d) := by
  apply Units.ext
  ext i j
  change algebraMap F K ((gramUnit m d).val i j) = _
  simp only [gramUnit, monomial_apply, gramCoeff]
  split_ifs <;> simp [unitMap, map_ofNat]

theorem bc_mem {g : MatGL (m + 1) F} (h : bc K g ∈ points m (unitMap K d)) :
    g ∈ points m d := by
  rw [mem_points_iff, twist_eq_self_iff, MonoidHom.mem_ker] at h ⊢
  constructor
  · rw [← bc_gram] at h
    apply Matrix.map_injective (algebraMap F K).injective
    change (algebraMap F K).mapMatrix _ = (algebraMap F K).mapMatrix _
    rw [map_mul, map_mul]
    exact h.1
  · apply Units.ext
    apply (algebraMap F K).injective
    rw [Units.val_one, map_one, Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]
    have h' := congrArg Units.val h.2
    rw [Matrix.GeneralLinearGroup.val_det_apply, Units.val_one] at h'
    exact h'

def readGL (hr : r ^ 2 = algebraMap F K d.val) (g : MatGL (m + 1) F) : MatGL (m + 1) K :=
  (splitting m d r hr)⁻¹ * bc K g * splitting m d r hr

theorem faithful (hr : r ^ 2 = algebraMap F K d.val) : (frame m d r hr).Faithful := by
  let B := splitting m d r hr
  refine ⟨fun g h e => ?_, ?_, fun g h => ?_⟩
  · have eq : readGL hr g.val = readGL hr h.val := Units.ext e
    rw [readGL, readGL, mul_left_inj, mul_right_inj] at eq
    exact Subtype.ext (bc_inj eq)
  · change (B⁻¹ * bc K (1 : MatGL (m + 1) F) * B).val = 1
    rw [map_one, mul_one, inv_mul_cancel, Units.val_one]
  · change (B⁻¹ * bc K (g.val * h.val) * B).val =
      ((B⁻¹ * bc K g.val * B) * (B⁻¹ * bc K h.val * B)).val
    rw [map_mul]
    congr 1
    group

theorem point_of_read (hr : r ^ 2 = algebraMap F K d.val) (X : MatGL (m + 1) K)
    (hx : SplitSO X) (g : MatGL (m + 1) F) (hg : bc K g * splitting m d r hr = splitting m d r hr * X) :
    ∃ z : points m d, (frame m d r hr).read z = X.val := by
  let B := splitting m d r hr
  have e : bc K g = B * X * B⁻¹ := eq_mul_inv_of_mul_eq hg
  have hg' : g ∈ points m d := by
    apply bc_mem (K := K)
    rw [e, conj_mem_points_iff, show B = wingBasis m r (root_ne_zero hr) from rfl,
      wingBasis_twist_form (d := unitMap K d) (root_ne_zero hr) hr]
    exact hx
  refine ⟨⟨g, hg'⟩, congrArg Units.val (show readGL hr g = X from ?_)⟩
  change B⁻¹ * bc K g * B = X
  rw [e]
  group

omit [CharZero K] in
theorem mul_swap (A : Matrix (EvenOrthogonal.MatrixModel.Coord m) (EvenOrthogonal.MatrixModel.Coord m) K) (i j : I (m + 1)) :
    (A * (swapMatrix m : MatGL (m + 1) K).val) i j = A i (Equiv.swap (mid m) (mid' m) j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Equiv.swap (mid m) (mid' m) j)]
  · simp [swapMatrix, monomial_apply]
  · intro l _ hl
    simp [swapMatrix, monomial_apply, hl]
  · simp

theorem wing_neg (r : K) (hr : r ≠ 0) :
    wingBasis m (-r) (neg_ne_zero.mpr hr) = wingBasis m r hr * swapMatrix m := by
  apply Units.ext
  ext i j
  rw [Units.val_mul, mul_swap, wingBasis_apply, wingBasis_apply, wingMap_apply, wingMap_apply]
  by_cases h : j = mid m
  · subst j
    simp [Pi.single_apply, mid_ne_mid', (mid_ne_mid' m).symm, div_eq_mul_inv]
    split_ifs <;> simp_all
  by_cases h' : j = mid' m
  · subst j
    simp [Pi.single_apply, mid_ne_mid', (mid_ne_mid' m).symm, div_eq_mul_inv]
    split_ifs <;> simp_all
  rw [Equiv.swap_apply_of_ne_of_ne h h']
  simp [Pi.single_apply, Ne.symm h, Ne.symm h']

theorem wing_linear (r : K) (hr : r ≠ 0) :
    (wingBasis m r hr).val = ((1 + r⁻¹) / 2) • (wingBasis m (1 : K) one_ne_zero).val +
      ((1 - r⁻¹) / 2) • (wingBasis m (-1 : K) (neg_ne_zero.mpr one_ne_zero)).val := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, wingBasis_apply, wingMap_apply]
  split_ifs <;> field_simp <;> ring

theorem sq_iff (hr : r ^ 2 = algebraMap F K d.val) :
    IsSquare d.val ↔ ∃ z : F, algebraMap F K z = r := by
  constructor
  · rintro ⟨z, hz⟩
    rw [hz, map_mul, ← sq] at hr
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hr with h | h
    · exact ⟨z, h.symm⟩
    · exact ⟨-z, by rw [map_neg, h]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z, (algebraMap F K).injective (by rw [map_mul, ← sq, hr])⟩

theorem descend (hr : r ^ 2 = algebraMap F K d.val) (x : MatGL (m + 1) F)
    (hx : SplitSO (bc K x)) (hc : ¬IsSquare d.val → Commute (swapMatrix m) (bc K x)) :
    ∃ z : points m d, (frame m d r hr).read z = (bc K x).val := by
  by_cases hs : IsSquare d.val
  · obtain ⟨w, ew⟩ := (sq_iff hr).mp hs
    have hw : w ≠ 0 := by rintro rfl; exact root_ne_zero hr (ew.symm.trans (map_zero _))
    let B := wingBasis m w hw
    have e : bc K B = splitting m d r hr := by
      unfold B splitting
      rw [bc_wing]
      congr 1
    refine point_of_read hr _ hx (B * x * B⁻¹) ?_
    rw [map_mul, map_mul, map_inv, e, inv_mul_cancel_right]
  let B := wingBasis m (1 : F) one_ne_zero
  let g := B * x * B⁻¹
  let C := wingBasis m (1 : K) one_ne_zero
  have e : bc K B = C := by
    unfold B C
    rw [bc_wing]
    congr 1
    exact map_one _
  have h1 : bc K g * C = C * bc K x := by
    unfold g
    rw [map_mul, map_mul, map_inv, e, inv_mul_cancel_right]
  have h2 : bc K g * (C * swapMatrix m) = (C * swapMatrix m) * bc K x := by
    rw [← mul_assoc, h1, mul_assoc, ← (hc hs).eq, ← mul_assoc]
  refine point_of_read hr _ hx g (Units.ext ?_)
  rw [Units.val_mul, Units.val_mul, splitting, wing_linear, wing_neg, mul_add, add_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  change _ • (bc K g * C).val + _ • (bc K g * (C * swapMatrix m)).val =
    _ • (C * bc K x).val + _ • ((C * swapMatrix m) * bc K x).val
  rw [h1, h2]

theorem independent (hr : r ^ 2 = algebraMap F K d.val) (hs : ¬IsSquare d.val)
    (a b : F) (he : (1 + r⁻¹) / 2 * algebraMap F K a + (1 - r⁻¹) / 2 * algebraMap F K b = 0) :
    a = 0 ∧ b = 0 := by
  have hr0 := root_ne_zero hr
  field_simp at he
  have e : r * algebraMap F K (a + b) = algebraMap F K (b - a) := by
    rw [map_add, map_sub]
    linear_combination he
  have hz : a + b = 0 := by
    by_contra h
    apply hs
    apply (sq_iff hr).mpr
    exact ⟨(b - a) / (a + b), by rw [map_div₀, ← e, mul_div_cancel_right₀ _
      ((map_ne_zero_iff _ (algebraMap F K).injective).mpr h)]⟩
  rw [hz, map_zero, mul_zero] at e
  have hd := (algebraMap F K).injective (e.symm.trans (map_zero _).symm)
  constructor
  · linear_combination hz / 2 - hd / 2
  · linear_combination hz / 2 + hd / 2

theorem must_commute (hr : r ^ 2 = algebraMap F K d.val) (hs : ¬IsSquare d.val)
    (x g : MatGL (m + 1) F) (h : readGL hr g = bc K x) : Commute (swapMatrix m) (bc K x) := by
  let A := wingBasis m (1 : F) one_ne_zero
  let B := wingBasis m (-1 : F) (neg_ne_zero.mpr one_ne_zero)
  have e1 : bc K A = wingBasis m (1 : K) one_ne_zero := by
    unfold A
    rw [bc_wing]
    congr 1
    exact map_one _
  have e2 : bc K B = wingBasis m (-1 : K) (neg_ne_zero.mpr one_ne_zero) := by
    unfold B
    rw [bc_wing]
    congr 1
    simp
  have h' : bc K g * splitting m d r hr = splitting m d r hr * bc K x := by
    rw [← h, readGL]; group
  have hv := congrArg Units.val h'
  rw [Units.val_mul, Units.val_mul, splitting, wing_linear, ← e1, ← e2, mul_add, add_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul] at hv
  have he (i j : I (m + 1)) :
      (g * A).val i j - (A * x).val i j = 0 ∧ (g * B).val i j - (B * x).val i j = 0 := by
    apply independent hr hs
    rw [map_sub, map_sub]
    have entry (X Y : MatGL (m + 1) F) : algebraMap F K ((X * Y).val i j) =
        ((bc K X).val * (bc K Y).val) i j := by
      change (bc K (X * Y)).val i j = _
      rw [map_mul, Units.val_mul]
    rw [entry, entry, entry, entry]
    have eq := congrArg (fun M : Square .even (m + 1) K => M i j) hv
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at eq
    linear_combination eq
  have ha : g * A = A * x := Units.ext (Matrix.ext fun i j => sub_eq_zero.mp (he i j).1)
  have hb : g * B = B * x := Units.ext (Matrix.ext fun i j => sub_eq_zero.mp (he i j).2)
  have h1 := congrArg (bc K) ha
  have h2 := congrArg (bc K) hb
  rw [map_mul, map_mul, e1] at h1
  rw [map_mul, map_mul, e2, wing_neg 1 one_ne_zero, ← mul_assoc, h1, mul_assoc, mul_assoc, mul_right_inj] at h2
  exact h2.symm

end BaseChange

theorem last_iff (i : Fin (m + 1)) : i.val = m ↔ i = Fin.last m := by simp [Fin.ext_iff]

theorem perm_swap (j : I (m + 1)) : row .even (swapLast (m + 1)) j =
    Equiv.swap (mid m) (mid' m) j := by
  have h (i : Fin (m + 1)) : row .even (swapLast (m + 1)) (left .even i) =
      Equiv.swap (mid m) (mid' m) (left .even i) := by
    rw [row_left]
    by_cases e : i.val = m
    · rw [(last_iff i).mp e]
      change (if decide (m + 1 = m + 1) then (mid m).rev else mid m) =
        Equiv.swap (mid m) (mid' m) (mid m)
      simp [rev_mid]
    have h₁ : left .even i ≠ mid m := fun h => e (congrArg Fin.val h)
    have h₂ : left .even i ≠ mid' m := fun h => i.isLt.ne (congrArg Fin.val h)
    simp [swapLast, e, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  rcases halves j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact h i
  · exact (perm_rev _ _).trans ((congrArg Fin.rev (h i)).trans (swap_rev _).symm)

variable {K : Type v} [Field K]

theorem exponent_row (a : Signed n) (x : Lattice n) (j : I n) :
    exponent .even (a.act x) (row .even a j) = exponent .even x j := by
  rcases halves j with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> cases h : a.flip i <;>
    simp [row_left, row_rev_left .even (by decide), exponent_left,
      exponent_rev_left .even (by decide), h, Signed.act]

theorem mono_diag (a : Signed n) (x : Lattice n) (t : Kˣ) (c : I n → Kˣ) :
    monomial (N := SplitBC.size .sp n) (perm a) c * diag K x t = diag K (a.act x) t * monomial (N := SplitBC.size .sp n) (perm a) c := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, diag_val, diag_val]
  ext i j
  rw [torus, torus, Matrix.mul_diagonal, Matrix.diagonal_mul, monomial_apply]
  split_ifs with e
  · subst i
    change _ = (t : K) ^ exponent .even (a.act x) (row .even a j) * _
    rw [exponent_row, mul_comm]
  · rw [zero_mul, mul_zero]

theorem swap_diag (x : Lattice (m + 1)) (t : Kˣ) :
    swapMatrix m * diag K x t = diag K ((swapLast _).act x) t * swapMatrix m := by
  have h : perm (swapLast (m + 1)) = Equiv.swap (mid m) (mid' m) := Equiv.ext perm_swap
  have e := mono_diag (swapLast _) x t 1
  rw [h] at e
  exact e

theorem swap_lift [CharZero K] (a : Signed (m + 1)) (ha : a.perm (Fin.last m) = Fin.last m) :
    Commute (swapMatrix m) (liftGL K a) := by
  let S := Equiv.swap (mid m) (mid' m)
  have hmid : perm a (mid m) = mid m ∨ perm a (mid m) = mid' m := by
    change row .even a (left .even (Fin.last m)) = _ ∨ row .even a (left .even (Fin.last m)) = _
    rw [row_left, ha]
    split
    · exact Or.inr (rev_mid m)
    · exact Or.inl rfl
  have hperm (j : I (m + 1)) : perm a (S j) = S (perm a j) := by
    have e : perm a (Equiv.swap (mid m) (mid' m) j) =
        Equiv.swap (perm a (mid m)) (perm a (mid' m)) (perm a j) := by
      simp [Equiv.swap_apply_def, apply_ite (perm a)]
    have hrev : perm a (mid' m) = (perm a (mid m)).rev := by rw [← perm_rev, rev_mid]
    unfold S
    rw [e, hrev]
    rcases hmid with h | h
    · rw [h, rev_mid]
    · rw [h, rev_mid', Equiv.swap_comm (mid' m)]
  have he : coeff .even K a (mid' m) = coeff .even K a (mid m) := by
    rw [← rev_mid]
    change coeff .even K a (left .even (Fin.last m)).rev = coeff .even K a (left .even (Fin.last m))
    rw [coeff_rev_left .even K (by decide), coeff_left]
    simp [leading, neg_one_pow_eq_parSign, parSign_inv]
  have hc (j : I (m + 1)) : coeff .even K a (S j) = coeff .even K a j := by
    by_cases h : j = mid m
    · rw [h]; exact (congrArg (coeff .even K a) (Equiv.swap_apply_left _ _)).trans he
    by_cases h' : j = mid' m
    · rw [h']; exact (congrArg (coeff .even K a) (Equiv.swap_apply_right _ _)).trans he.symm
    rw [show S j = j from Equiv.swap_apply_of_ne_of_ne h h']
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, lift_val]
  ext i j
  rw [mul_swap, Matrix.mul_apply, Finset.sum_eq_single (show EvenOrthogonal.MatrixModel.Coord m from perm a j)]
  · rw [swapMatrix, monomial_apply]
    change (if i = S (perm a j) then (1 : K) else 0) *
        (if perm a j = perm a j then coeff .even K a j else 0) =
      if perm a (S j) = i then coeff .even K a (S j) else 0
    rw [hperm, hc, ite_eq_left rfl]
    by_cases hi : i = S (perm a j)
    · rw [ite_eq_left hi, ite_eq_left hi.symm, one_mul]
    · rw [ite_eq_right hi, ite_eq_right (Ne.symm hi), zero_mul]
  · intro k _ hk
    simp [matrix, show row .even a j ≠ k from Ne.symm hk]
  · simp

variable {F : Type u} [Field F] [CharZero F] [CharZero K] [Algebra F K] {d : Fˣ} {r : K}

theorem matrix_point (hr : r ^ 2 = algebraMap F K d.val) (a : Signed (m + 1))
    (he : Even a.flips.card) (ha : ¬IsSquare d.val → a.perm (Fin.last m) = Fin.last m) :
    ∃ g : points m d, (frame m d r hr).read g = matrix .even K a := by
  rw [← lift_val, ← bc_lift (F := F)]
  apply descend hr
  · rw [bc_lift]; exact lift_so _ _ he
  · intro hs; rw [bc_lift]; exact swap_lift a (ha hs)

theorem diag_point (hr : r ^ 2 = algebraMap F K d.val) (x : Lattice (m + 1))
    (hx : ¬IsSquare d.val → (swapLast _).act x = x) (t : Fˣ) :
    ∃ g : points m d, (frame m d r hr).read g = torus .even K x (unitMap K t) := by
  rw [← diag_val, ← bc_diag]
  apply descend hr
  · rw [bc_diag]; exact diag_so _ _ _
  · intro hs
    rw [bc_diag]
    exact (swap_diag x _).trans (by rw [hx hs])

theorem two_inj : Function.Injective fun i : ℤ => (2 : K) ^ i := by
  intro i j h
  apply zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num)
  apply Rat.cast_injective (α := K)
  simpa only [Rat.cast_zpow, Rat.cast_ofNat] using h

abbrev two (K : Type*) [Field K] [CharZero K] := Units.mk0 (2 : K) two_ne_zero

theorem map_two : unitMap K (two F) = two K := by
  apply Units.ext
  exact map_ofNat (algebraMap F K) 2

theorem diag_inj : Function.Injective fun x : Lattice n => diag K x (two K) := by
  intro x y h
  ext i
  have e := congrArg (fun A : MatGL n K => A.val (left .even i) (left .even i)) h
  apply two_inj (K := K)
  simpa only [diag_val, torus, Matrix.diagonal_apply_eq, exponent_left, two, Units.val_mk0] using e

end Geometry
end Langlands.Endoscopy.ClassicalTits.Even
