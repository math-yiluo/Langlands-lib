import Langlands.Endoscopy.Classical.TitsEvenAction
import Langlands.Endoscopy.Classical.TitsBlocksProof
import Langlands.Endoscopy.Classical.TitsBCClassificationProof
import Langlands.Endoscopy.Tempered.EvenSignedLiftProof

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even.Chart

open EvenOrthogonal (Cuts)
open EvenOrthogonal.MatrixModel (mid mid' wingBasis gramUnit splitGram)
open SelfDualBlocks
open BC.Transporter (perm scalar)
open scoped _root_.Matrix

universe u v

variable {n m : ℕ} {F : Type u} [Field F] [CharZero F]
  {K : Type v} [Field K] [CharZero K] [Algebra F K]

abbrev I (n : ℕ) := Coord .even n

abbrev P (a : Signed n) : Equiv.Perm (I n) := perm (k := .even) (by decide) a

variable (F) in
def mono (a : Signed n) : GeneralLinear (Kind.even.dim n) F := monomial (P a) (scalar F .even a)

theorem mono_val (a : Signed n) : (mono F a).val = matrix .even F a := by
  ext i j
  rw [mono, monomial_apply, matrix]
  change (if i = row .even a j then coeff .even F a j else 0) = _
  simp only [eq_comm]

def sides (n : ℕ) : Fin n × Bool ≃ I n := by
  let f : Fin n × Bool → I n := fun (i,t) => if t then (left .even i).rev else left .even i
  refine Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩)
  · intro i
    rcases coord_cases _ i with ⟨j, rfl⟩ | ⟨_, j, rfl⟩ | ⟨hi, hi'⟩
    · exact ⟨(j, false), rfl⟩
    · exact ⟨(j, true), rfl⟩
    · have hu : i.val < 2 * n := i.isLt
      rw [Fin.val_rev] at hi'; simp only [Kind.dim] at hi'; omega
  · simp [I, Coord, Kind.dim, Fintype.card_prod, mul_comm]

theorem sign_perm (a : Signed n) : Equiv.Perm.sign (P a) = (-1) ^ a.flips.card := by
  let s : Fin n → Equiv.Perm Bool := fun i => if a.flip i then Equiv.swap false true else 1
  let q : Equiv.Perm (Fin n × Bool) :=
    Equiv.prodCongrLeft (fun _ : Bool => a.perm) * Equiv.prodCongrRight s
  have h : Equiv.Perm.sign q = Equiv.Perm.sign (P a) := by
    apply Equiv.Perm.sign_eq_sign_of_equiv _ _ (sides n)
    rintro ⟨i,t⟩
    change (if s i t then (left .even (a.perm i)).rev else left .even (a.perm i)) =
      row .even a (if t then (left .even i).rev else left .even i)
    cases t <;> cases hi : a.flip i <;>
      simp [s, hi, row_left, row_rev_left .even (by decide)]
  rw [← h]
  unfold q
  rw [map_mul, Equiv.Perm.sign_prodCongrLeft, Equiv.Perm.sign_prodCongrRight,
    Fintype.prod_bool, Int.units_mul_self, one_mul]
  have he (i : Fin n) : Equiv.Perm.sign (s i) = if a.flip i then -1 else 1 := by
    unfold s; split <;> simp [Equiv.Perm.sign_swap (show false ≠ true by decide)]
  simp only [he, ← Finset.prod_filter, Finset.prod_const, Signed.flips]

variable (F) in
theorem paired (a : Signed n) (i : I n) : coeff .even F a i * coeff .even F a i.rev = 1 := by
  obtain ⟨⟨j,t⟩, rfl⟩ := (sides n).surjective i
  change coeff .even F a (if t then (left .even j).rev else left .even j) *
    coeff .even F a (if t then (left .even j).rev else left .even j).rev = 1
  cases t <;> simp [coeff_left, coeff_rev_left .even F (by decide), BC.Transporter.leading_ne F a j]

variable (F) in
theorem det_mono (a : Signed n) : (mono F a).val.det = parSign F a.flips.card := by
  rw [mono, det_monomial, sign_perm]
  change (↑(↑((-1 : ℤˣ) ^ a.flips.card) : ℤ) : F) * (∏ i, coeff .even F a i) = _
  have h : ∏ i, coeff .even F a i = 1 := by
    rw [← Equiv.prod_comp (sides n), Fintype.prod_prod_type]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Fintype.prod_bool, mul_comm]
    exact paired F a (left .even j)
  rw [h, mul_one, ← neg_one_pow_eq_parSign]
  push_cast
  rfl

abbrev G (n : ℕ) (F : Type*) [Field F] := GeneralLinear (SplitBC.size .sp n) F
abbrev J (n : ℕ) := SplitBC.Index .sp n

def N (F : Type*) [Field F] [CharZero F] (a : Signed n) : G n F := mono F a

abbrev Q (a : Signed n) : Equiv.Perm (J n) := P a

theorem N_apply (a : Signed n) (i j : J n) : (N F a).val i j =
    if Q a j = i then coeff .even F a j else 0 := congrFun (congrFun (mono_val a) i) j

variable (F) in
theorem split_isometry (a : Signed (m + 1)) :
    (N F a).valᵀ * (splitGram m).val * (N F a).val = (splitGram m).val := by
  have hg : ((splitGram m : G (m+1) F)).val =
      Matrix.of fun x y : J (m+1) => if y = x.rev then (1 : F) else 0 := by
    ext i j
    rw [splitGram, monomial_apply, Matrix.of_apply]
    have h : i = j.rev ↔ j = i.rev := by rw [← Fin.rev_inj (i := i), Fin.rev_rev, eq_comm]
    simp [h]
  rw [hg]
  exact monomial_transpose_mul_mul (P a) (scalar F .even a) (fun _ => 1)
    (BC.Transporter.rev_perm .sp a) (fun i => (mul_one _).trans (paired F a i))

open EvenOrthogonal.MatrixModel (wingBasis_transpose_mul_mul gramCoeff)
open Matrix.GeneralLinearGroup (map)

variable {d : Fˣ} {r : K}

theorem map_gram (m : ℕ) (d : Fˣ) (K : Type v) [Field K] [CharZero K] [Algebra F K] :
    (gramUnit m d).val.map (algebraMap F K) = (gramUnit m (Units.map (algebraMap F K) d)).val := by
  ext i j
  rw [Matrix.map_apply, gramUnit, gramUnit, monomial_apply, monomial_apply]
  have h2 : algebraMap F K 2 = 2 := by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  split_ifs <;> simp [gramCoeff, apply_ite (fun x : Fˣ => (x : F))]
  split_ifs <;> simp [h2]

theorem map_N (K : Type v) [Field K] [CharZero K] [Algebra F K] (a : Signed n) :
    Matrix.GeneralLinearGroup.map (algebraMap F K) (N F a) = N K a := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, N_apply, N_apply]
  split <;> [skip; exact map_zero _]
  suffices ∀ x : I n, algebraMap F K (coeff .even F a x) = coeff .even K a x from this j
  intro x
  obtain ⟨⟨t,b⟩, rfl⟩ := (sides n).surjective x
  change algebraMap F K (coeff .even F a (if b then (left .even t).rev else left .even t)) =
    coeff .even K a (if b then (left .even t).rev else left .even t)
  cases b <;> simp [coeff_left, coeff_rev_left .even _ (by decide), leading]

theorem mem_of_read {a : Signed (m + 1)} (hr : r ^ 2 = algebraMap F K d)
    {g : G (m+1) F}
    (h : Matrix.GeneralLinearGroup.map (algebraMap F K) g * splitting m d r hr =
      splitting m d r hr * N K a) :
    ∃ v : fullPoints m d, v.val = g ∧ (fullFrame m d r hr).read v = matrix .even K a ∧
      (v ∈ special m d ↔ (a.flips.card : ZMod 2) = 0) := by
  let W := splitting m d r hr
  let X := Matrix.GeneralLinearGroup.map (algebraMap F K) g
  let A := (gramUnit m d).val.map (algebraMap F K)
  have hw : W.valᵀ * A * W.val = (splitGram m).val := by
    unfold A
    rw [map_gram]
    exact wingBasis_transpose_mul_mul (root_ne_zero hr) hr
  have hx : X.val * W.val = W.val * (N K a).val := congrArg Units.val h
  have hform : X.valᵀ * A * X.val = A := by
    apply (Units.mul_left_inj W).mp
    have hu : IsUnit W.valᵀ := ⟨⟨W.valᵀ, W.invᵀ, by rw [← Matrix.transpose_mul, W.inv_val,
      Matrix.transpose_one], by rw [← Matrix.transpose_mul, W.val_inv, Matrix.transpose_one]⟩, rfl⟩
    apply hu.mul_right_inj.mp
    simp only [← mul_assoc]
    rw [← Matrix.transpose_mul, hx, Matrix.transpose_mul, mul_assoc (_ * _ * _), hx]
    simpa only [← hw, mul_assoc] using split_isometry K a
  have hg : g ∈ fullPoints m d := by
    rw [fullPoints, UnitaryGroup.mem_ofForm_iff]
    change g.valᵀ * (gramUnit m d).val * g.val = _
    apply Matrix.map_injective (algebraMap F K).injective
    simp only [Matrix.map_mul]
    exact hform
  refine ⟨⟨g, hg⟩, rfl, ?_, ?_⟩
  · have e : W⁻¹ * X * W = N K a := by rw [mul_assoc, show X * W = _ from h, inv_mul_cancel_left]
    exact (congrArg Units.val e).trans (mono_val a)
  · have hd := congrArg (fun x : G (m+1) K => x.val.det) h
    simp only [Units.val_mul, Matrix.det_mul] at hd
    rw [mul_comm _ (N K a).val.det, mul_left_inj' (show W.val.det ≠ 0 from (Matrix.GeneralLinearGroup.det W).ne_zero)] at hd
    have hd' : algebraMap F K g.val.det = parSign K a.flips.card := by
      rw [RingHom.map_det]
      exact hd.trans (det_mono K a)
    change g ∈ fullPoints m d ∧ GeneralLinear.determinant g = 1 ↔ _
    rw [and_iff_right hg, Units.ext_iff]
    change g.val.det = 1 ↔ _
    rw [← (algebraMap F K).injective.eq_iff, hd', map_one]
    generalize (a.flips.card : ZMod 2) = z
    rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) z with rfl|rfl <;> norm_num [parSign, ZMod.val_one]

open EvenOrthogonal.MatrixModel (wingMap_apply wingBasis_apply mid_ne_mid' rev_mid rev_mid'
  coord)
open EvenOrthogonal.MatrixModel.Comparison (coordEquiv rep rep_apply coord_injective)

def changeLast (z : ZMod 2) (a : Signed n) := if z = 0 then a else (swapLast n).comp a

theorem changeLast_parity (z : ZMod 2) (a : Signed (m+1)) :
    ((changeLast z a).flips.card : ZMod 2) = (a.flips.card : ZMod 2) + z := by
  have h : (swapLast (m + 1)).flips = {Fin.last m} := by
    ext i
    simp [Signed.flips, swapLast, Fin.ext_iff]
  unfold changeLast
  split_ifs with hz
  · simp [hz]
  · have hz' : z = 1 := by revert z; decide
    rw [flips_comp_parity, h, Finset.card_singleton, Nat.cast_one, hz', add_comm]

theorem crossings_swap (a : Signed n) (i : Fin n) :
    crossings ((swapLast n).comp a) i = crossings a i := by
  unfold crossings
  congr 1
  ext j
  by_cases hi : (a.perm i).val + 1 = n
  · have h (hij : i < j) : a.perm j < a.perm i := by
      have := a.perm.injective.ne hij.ne
      omega
    by_cases hj : (a.perm j).val + 1 = n
    · have hij : i = j := a.perm.injective (by omega)
      subst j; simp
    · simp [comp_perm, comp_flip, swapLast, hj]; grind
  · by_cases hj : (a.perm j).val + 1 = n
    · have h : ¬ a.perm j < a.perm i := by omega
      simp [comp_perm, comp_flip, swapLast, hi, h]
    · simp [comp_perm, comp_flip, swapLast, hi, hj]

omit [CharZero F] in
theorem coeff_swap (a : Signed n) (i : I n) :
    coeff .even F ((swapLast n).comp a) i = coeff .even F a i := by
  rcases coord_cases _ i with ⟨j, rfl⟩ | ⟨h, j, rfl⟩ | ⟨hi, hi'⟩
  · simp [coeff_left, leading, crossings_swap]
  · simp [coeff_rev_left _ _ h, leading, crossings_swap]
  · have : i.val < 2 * n := i.isLt
    rw [Fin.val_rev] at hi'; simp only [Kind.dim] at hi'; omega

abbrev L (i : Fin n) : J n := left .even i

theorem Q_left (a : Signed n) (i : Fin n) : Q a (L i) =
    if a.flip i then (L (a.perm i)).rev else L (a.perm i) := row_left .even a i

theorem Q_rev (a : Signed n) (i : J n) : Q a i.rev = (Q a i).rev :=
  BC.Transporter.rev_perm .sp a i

theorem swap_row (i : J (m+1)) : Q (swapLast (m+1)) i = Equiv.swap (mid m) (mid' m) i := by
  have first (k : Fin (m+1)) : Q (swapLast (m+1)) (L k) = Equiv.swap (mid m) (mid' m) (L k) := by
    rw [Q_left]
    by_cases hk : k.val = m
    · have e : L k = mid m := Fin.ext hk
      simp [swapLast, hk, e, rev_mid]
    · have e : L k ≠ mid m := fun h => hk (congrArg Fin.val h)
      have e' : L k ≠ mid' m := fun h => k.isLt.ne (congrArg Fin.val h)
      simp [swapLast, hk, Equiv.swap_apply_of_ne_of_ne e e']
  obtain ⟨⟨k,t⟩, rfl⟩ := (show Function.Surjective (fun z => (sides (m+1) z : J (m+1))) from
    (sides (m+1)).surjective) i
  cases t
  · exact first k
  change Q (swapLast (m+1)) (L k).rev = Equiv.swap (mid m) (mid' m) (L k).rev
  rw [Q_rev, first]
  by_cases h : L k = mid m
  · rw [h, Equiv.swap_apply_left, rev_mid', rev_mid, Equiv.swap_apply_right]
  have h' : L k ≠ mid' m := fun he => k.isLt.ne (congrArg Fin.val he)
  rw [Equiv.swap_apply_of_ne_of_ne h h', Equiv.swap_apply_of_ne_of_ne]
  · intro he; exact h' (by rw [← rev_mid, ← he, Fin.rev_rev])
  · intro he; exact h (by rw [← rev_mid', ← he, Fin.rev_rev])

def E (m : ℕ) (d : Fˣ) (z : ZMod 2) : G (m+1) F :=
  rep m d (EvenOrthogonal.component m d (Tempered.EvenSignedLift.sgn z))

omit [CharZero F] in
theorem E_zero : E m d 0 = 1 := by simp [E, Tempered.EvenSignedLift.sgn]

omit [CharZero F] in
theorem E_ne {z : ZMod 2} (hz : z ≠ 0) : (E m d z).val = epsilonMatrix m := by
  have e : E m d z = rep m d (EvenOrthogonal.epsilon m d) := by
    simp [E, Tempered.EvenSignedLift.sgn, hz, EvenOrthogonal.component]
  rw [e]
  ext i j
  obtain ⟨x, rfl⟩ := (coordEquiv m).surjective i
  obtain ⟨y, rfl⟩ := (coordEquiv m).surjective j
  change (rep m d (EvenOrthogonal.epsilon m d)).val (coord m x) (coord m y) = _
  rw [rep_apply, epsilonMatrix, Matrix.diagonal_apply]
  change (if x = .inr none then -(Pi.single y 1 : EvenOrthogonal.Space m F) x else (Pi.single y 1 : EvenOrthogonal.Space m F) x) =
    if coord m x = coord m y then (if coord m x = coord m (.inr none) then -1 else 1) else 0
  simp only [Pi.single_apply, (coord_injective m).eq_iff]
  split_ifs <;> simp

theorem mul_N (A : G n F) (a : Signed n) (i j : J n) :
    (A * N F a).val i j = A.val i (Q a j) * coeff .even F a j := by
  simp [Matrix.mul_apply, N_apply]

theorem N_mul (A : G n F) (a : Signed n) (i j : J n) :
    (N F a * A).val (Q a i) j = coeff .even F a i * A.val i j := by
  simp [Matrix.mul_apply, N_apply]

omit [CharZero F] in
theorem coeff_rev (a : Signed n) (i : J n) : coeff .even F a i.rev = coeff .even F a i := by
  suffices ∀ x : I n, coeff .even F a x.rev = coeff .even F a x from this i
  intro x
  obtain ⟨⟨j,t⟩, rfl⟩ := (sides n).surjective x
  change coeff .even F a (if t then (left .even j).rev else left .even j).rev =
    coeff .even F a (if t then (left .even j).rev else left .even j)
  cases t <;> simp [coeff_left, coeff_rev_left .even F (by decide), leading, ← inv_pow]

theorem wing_comm {a : Signed (m+1)} (hp : a.perm (Fin.last m) = Fin.last m)
    (hf : a.flip (Fin.last m) = false) {w : F} (hw : w ≠ 0) :
    N F a * wingBasis m w hw = wingBasis m w hw * N F a := by
  have h : Q a (mid m) = mid m := by
    change Q a (L (Fin.last m)) = L (Fin.last m)
    rw [Q_left, hf, hp]; rfl
  have h' : Q a (mid' m) = mid' m := by rw [← rev_mid, Q_rev, h]
  have he (i : J (m+1)) : Q a i = mid m ↔ i = mid m := by rw [← h, (Q a).injective.eq_iff, h]
  have he' (i : J (m+1)) : Q a i = mid' m ↔ i = mid' m := by rw [← h', (Q a).injective.eq_iff, h']
  have hc : coeff .even F a (mid' m) = coeff .even F a (mid m) := by rw [← rev_mid, coeff_rev]
  ext x j
  obtain ⟨i,rfl⟩ := (Q a).surjective x
  rw [N_mul, mul_N, wingBasis_apply, wingBasis_apply]
  simp only [wingMap_apply, he, he', Pi.single_apply, eq_comm (a := mid m),
    eq_comm (a := mid' m), (Q a).injective.eq_iff]
  split_ifs <;> subst_vars <;> simp_all only [mul_comm, zero_add, add_zero, sub_self, zero_div,
    zero_mul, one_mul, sub_zero, zero_sub]

variable (m) in
theorem map_wing (K : Type v) [Field K] [CharZero K] [Algebra F K]
    {w : F} (hw : w ≠ 0) {r : K} (hr : r ≠ 0) (he : algebraMap F K w = r) :
    map (algebraMap F K) (wingBasis m w hw) = wingBasis m r hr := by
  ext i j
  rw [Matrix.GeneralLinearGroup.map_apply, wingBasis_apply, wingBasis_apply]
  simp only [wingMap_apply, Pi.single_apply]
  have h2 : algebraMap F K 2 = 2 := by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  split_ifs <;> simp [he, h2, one_div]

theorem wing_flip {w : F} (hw : w ≠ 0) {z : ZMod 2} (hz : z ≠ 0) :
    E m d z * wingBasis m w hw = wingBasis m (-w) (neg_ne_zero.mpr hw) := by
  ext i j
  rw [Units.val_mul, E_ne hz, epsilonMatrix, Matrix.diagonal_mul, wingBasis_apply,
    wingBasis_apply, wingMap_apply, wingMap_apply]
  by_cases hi : i = mid m
  · simp [hi, mid_ne_mid']
  · split_ifs <;> simp [div_neg]

theorem wing_swap {w : F} (hw : w ≠ 0) (a : Signed (m+1)) :
    wingBasis m (-w) (neg_ne_zero.mpr hw) * N F a =
      wingBasis m w hw * N F ((swapLast (m+1)).comp a) := by
  have hr (j : J (m+1)) : Q ((swapLast (m+1)).comp a) j = Equiv.swap (mid m) (mid' m) (Q a j) :=
    (row_comp _ (k := .even) (a := a) (fun h => by cases h) j).trans (swap_row _)
  ext i j
  rw [mul_N, mul_N, hr]
  erw [coeff_swap (F := F) a j]
  congr 1
  generalize Q a j = x
  rw [wingBasis_apply, wingBasis_apply, wingMap_apply, wingMap_apply]
  by_cases hx : x = mid m
  · subst x
    simp only [Equiv.swap_apply_left, Pi.single_apply, mid_ne_mid', (mid_ne_mid' m).symm, ↓reduceIte]
    split_ifs <;> simp_all [div_eq_mul_inv]
  by_cases hx' : x = mid' m
  · subst x
    simp only [Equiv.swap_apply_right, Pi.single_apply, mid_ne_mid', (mid_ne_mid' m).symm, ↓reduceIte]
    split_ifs <;> simp_all [div_eq_mul_inv]
  rw [Equiv.swap_apply_of_ne_of_ne hx hx']
  simp [Pi.single_apply, Ne.symm hx, Ne.symm hx']

theorem E_read (hr : r ^ 2 = algebraMap F K d) (a : Signed (m+1)) (z : ZMod 2) :
    map (algebraMap F K) (E m d z) * (splitting m d r hr * N K a) =
      splitting m d r hr * N K (changeLast z a) := by
  unfold changeLast
  split_ifs with hz
  · rw [hz, E_zero, map_one, one_mul]
  let d' : Kˣ := Units.map (algebraMap F K).toMonoidHom d
  have he : map (algebraMap F K) (E m d z) = E m d' z := by
    ext i j
    rw [Matrix.GeneralLinearGroup.map_apply, E_ne hz, E_ne hz]
    simp [epsilonMatrix, Matrix.diagonal_apply, apply_ite (algebraMap F K)]
  rw [he, ← mul_assoc, splitting, wing_flip _ hz, wing_swap]

end Langlands.Endoscopy.ClassicalTits.Even.Chart
