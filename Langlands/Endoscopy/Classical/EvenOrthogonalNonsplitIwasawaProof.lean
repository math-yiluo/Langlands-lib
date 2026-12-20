import Langlands.Endoscopy.Classical.ClassicalIwasawaStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalNormModel
import Langlands.Endoscopy.Classical.IsotropicFlagReduction
import Langlands.LinearAlgebra.EpsilonHermitian.Chord
import Langlands.Group.Unitary.EpsilonForm

/-!
# Iwasawa decomposition for nonsplit even special orthogonal Jacquet cells

For a discriminant `d` without square root, the stabilizer `normModel` of the lattice
`normVectors` gives the Iwasawa decomposition of `points m d` for every standard parabolic.
The flag reduction of `IsotropicFlagReduction` reduces this to moving a single isotropic
vector into a coordinate line by an element of `normModel` fixing the preceding columns.
After scaling by a coordinate of largest valuation off the binary plane, the vector lies in
`normVectors` and has a coordinate `1`; at most three reflections along chords (`chordMatrix`),
each integral because the relevant pairing is `-1`, move it to the coordinate line, and the
diagonal sign change of the second plane coordinate corrects the determinant.

When the norm-integral pairs of the binary plane are exactly the integral pairs, `normVectors`
is the lattice of integral vectors and `normModel` is the integral model `integralModel F s`
(`normModel_eq_integralModel`), which is then itself a compact model
(`compactModel_integralModel`). `normPlane_iff_of_residue` gives a residue criterion for this.
-/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open GeneralLinear SelfDualBlocks ValuativeRel
open scoped _root_.Matrix Langlands.PadicField.CanonicalLocalField

universe u

/-! ### Coordinates and the form -/

section Form

variable {m : ℕ}

theorem ne_mid_iff {y : Coord m} : y ≠ mid m ↔ y.val ≠ m := by
  rw [Ne, Fin.ext_iff, val_mid]

theorem ne_mid'_iff {y : Coord m} : y ≠ mid' m ↔ y.val ≠ m + 1 := by
  rw [Ne, Fin.ext_iff, val_mid']

theorem val_rev_coord (y : Coord m) : y.rev.val = 2 * m + 1 - y.val := by
  rw [Fin.val_rev]
  simp only [SplitBC.size]
  omega

theorem val_lt_coord (y : Coord m) : y.val < 2 * m + 2 := by
  have := y.isLt
  simp only [SplitBC.size] at this
  omega

theorem rev_ne_mid_of_ne {y : Coord m} (h : y ≠ mid' m) : y.rev ≠ mid m := by
  intro e
  apply h
  rw [← rev_mid, ← e, Fin.rev_rev]

theorem rev_ne_mid'_of_ne {y : Coord m} (h : y ≠ mid m) : y.rev ≠ mid' m := by
  intro e
  apply h
  rw [← rev_mid', ← e, Fin.rev_rev]

theorem pairPerm_pairPerm (y : Coord m) : pairPerm m (pairPerm m y) = y := by
  by_cases h : y = mid m
  · rw [h, pairPerm_mid, pairPerm_mid]
  by_cases h' : y = mid' m
  · rw [h', pairPerm_mid', pairPerm_mid']
  rw [pairPerm_of_ne h h', pairPerm_of_ne (rev_ne_mid_of_ne h') (rev_ne_mid'_of_ne h),
    Fin.rev_rev]

theorem pairPerm_symm_apply (y : Coord m) : (pairPerm m).symm y = pairPerm m y :=
  ((pairPerm m).symm_apply_eq).mpr (pairPerm_pairPerm y).symm

variable {F : Type u} [Field F] [NeZero (2 : F)]

omit [NeZero (2 : F)] in
theorem involutive_algHom_id : Function.Involutive (AlgHom.id F F) := fun _ => rfl

theorem gramCoeff_pairPerm (d : Fˣ) (y : Coord m) :
    gramCoeff m d (pairPerm m y) = gramCoeff m d y := by
  by_cases h : y = mid m
  · rw [h, pairPerm_mid]
  by_cases h' : y = mid' m
  · rw [h', pairPerm_mid']
  rw [pairPerm_of_ne h h', gramCoeff_of_ne d h h',
    gramCoeff_of_ne d (rev_ne_mid_of_ne h') (rev_ne_mid'_of_ne h)]

theorem gramUnit_symm (d : Fˣ) (x y : Coord m) :
    (gramUnit m d : Matrix (Coord m) (Coord m) F) y x =
      (gramUnit m d : Matrix (Coord m) (Coord m) F) x y := by
  rw [gramUnit, monomial_apply, monomial_apply]
  by_cases h : x = pairPerm m y
  · have h2 : y = pairPerm m x := by rw [h, pairPerm_pairPerm]
    rw [ite_eq_left h2, ite_eq_left h, h, gramCoeff_pairPerm]
  · have h2 : y ≠ pairPerm m x := fun e => h (by rw [e, pairPerm_pairPerm])
    rw [ite_eq_right h2, ite_eq_right h]

variable (m) in
/-- The symmetric bilinear form with Gram matrix `gramUnit m d`, preserved by `points m d`. -/
def gramForm (d : Fˣ) :
    EpsilonHermitianForm (UnitaryGroup.ringInvo (AlgHom.id F F) involutive_algHom_id) 1
      (Coord m → F) :=
  UnitaryGroup.epsilonFormOf (AlgHom.id F F) involutive_algHom_id 1
    (gramUnit m d : Matrix (Coord m) (Coord m) F) fun i j => by
      rw [gramUnit_symm]
      simp

theorem gramForm_apply (d : Fˣ) (x y : Coord m → F) :
    gramForm m d x y = ∑ a, x a * ((gramCoeff m d (pairPerm m a) : F) * y (pairPerm m a)) := by
  rw [gramForm, UnitaryGroup.epsilonFormOf_apply, dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [gramUnit, monomial_mulVec_apply, pairPerm_symm_apply]
  rfl

theorem gramForm_single_left (d : Fˣ) {a : Coord m} (h : a ≠ mid m) (h' : a ≠ mid' m)
    (y : Coord m → F) : gramForm m d (Pi.single a 1) y = y a.rev := by
  rw [gramForm_apply, Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, one_mul, pairPerm_of_ne h h',
      gramCoeff_of_ne d (rev_ne_mid_of_ne h') (rev_ne_mid'_of_ne h), Units.val_one, one_mul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_mul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

theorem gramForm_comm (d : Fˣ) (x y : Coord m → F) : gramForm m d x y = gramForm m d y x := by
  rw [(gramForm m d).conj_swap y x, Units.val_one, Int.cast_one, one_mul]
  rfl

theorem gramForm_single_right (d : Fˣ) {b : Coord m} (h : b ≠ mid m) (h' : b ≠ mid' m)
    (x : Coord m → F) : gramForm m d x (Pi.single b 1) = x b.rev := by
  rw [gramForm_comm, gramForm_single_left d h h']

variable (m) in
/-- The pairings of the left axes with the right axes. -/
def halfPair (x y : Coord m → F) : F :=
  ∑ a : Coord m, if a.val < m then x a * y a.rev else 0

/-- The form splits into the pairing of the left axes with the right axes, its transpose and
the binary plane. -/
theorem gramForm_eq (d : Fˣ) (x y : Coord m → F) :
    gramForm m d x y = halfPair m x y + halfPair m y x +
      2 * (x (mid m) * y (mid m) - d * x (mid' m) * y (mid' m)) := by
  have hrev : halfPair m y x =
      ∑ a : Coord m, if a.rev.val < m then x a * y a.rev else 0 := by
    rw [halfPair]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun a => ?_
    simp only [Fin.revPerm_apply, Fin.rev_rev, mul_comm]
  have hmid : 2 * (x (mid m) * y (mid m) - d * x (mid' m) * y (mid' m)) =
      ∑ a : Coord m, ((if a = mid m then 2 * (x a * y a) else 0) +
        (if a = mid' m then -(2 * d) * (x a * y a) else 0)) := by
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring
  rw [hrev, hmid, halfPair, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, gramForm_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha := val_lt_coord a
  have hr := val_rev_coord a
  have hmm := mid_ne_mid' m
  by_cases h : a = mid m
  · have h1 : ¬ a.val < m := by rw [h, val_mid]; omega
    have h2 : ¬ a.rev.val < m := by rw [hr, h, val_mid]; omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h, ite_eq_right (by rw [h]; exact hmm), h,
      pairPerm_mid]
    simp [gramCoeff]
    ring
  by_cases h' : a = mid' m
  · have h1 : ¬ a.val < m := by rw [h', val_mid']; omega
    have h2 : ¬ a.rev.val < m := by rw [hr, h', val_mid']; omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h, ite_eq_left h', h', pairPerm_mid']
    simp [gramCoeff, hmm.symm]
    ring
  have hv := ne_mid_iff.mp h
  have hv' := ne_mid'_iff.mp h'
  rw [pairPerm_of_ne h h', gramCoeff_of_ne d (rev_ne_mid_of_ne h') (rev_ne_mid'_of_ne h),
    ite_eq_right h, ite_eq_right h', Units.val_one, one_mul]
  by_cases hl : a.val < m
  · rw [ite_eq_left hl, ite_eq_right (by omega)]
    ring
  · rw [ite_eq_right hl, ite_eq_left (by omega)]
    ring

theorem gramForm_self (d : Fˣ) (x : Coord m → F) :
    gramForm m d x x = 2 * (halfPair m x x + (x (mid m) ^ 2 - d * x (mid' m) ^ 2)) := by
  rw [gramForm_eq]
  ring

theorem mem_ofForm_iff_gramForm (d : Fˣ) (g : GeneralLinear (SplitBC.size .sp (m + 1)) F) :
    g ∈ UnitaryGroup.ofForm (AlgHom.id F F) (gramUnit m d : Matrix (Coord m) (Coord m) F) ↔
      ∀ x y, gramForm m d (g.val *ᵥ x) (g.val *ᵥ y) = gramForm m d x y :=
  UnitaryGroup.mem_ofForm_iff_epsilonFormOf _ _ g

/-- Elements preserving the form have determinant `1` or `-1`. -/
theorem det_eq_one_or_of_mem_ofForm (d : Fˣ) {g : GeneralLinear (SplitBC.size .sp (m + 1)) F}
    (hg : g ∈ UnitaryGroup.ofForm (AlgHom.id F F) (gramUnit m d : Matrix (Coord m) (Coord m) F)) :
    g.val.det = 1 ∨ g.val.det = -1 := by
  rw [UnitaryGroup.mem_ofForm_iff, AlgHom.coe_id, Matrix.map_id] at hg
  have h := congrArg Matrix.det hg
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h
  have hJ : (gramUnit m d : Matrix (Coord m) (Coord m) F).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)).ne_zero
  apply mul_self_eq_one_iff.mp
  apply mul_left_cancel₀ hJ
  linear_combination h

variable (m) in
/-- The sign change of the second coordinate of the binary plane. -/
def planeSign (y : Coord m) : Fˣ := if y = mid' m then -1 else 1

omit [NeZero (2 : F)] in
theorem isPlaneSigned_planeSign :
    IsPlaneSigned (Equiv.refl (Coord m)) (planeSign m (F := F)) where
  fix_mid := rfl
  fix_mid' := rfl
  sign y := by
    unfold planeSign
    split_ifs <;> simp

omit [NeZero (2 : F)] in
theorem det_planeSign :
    ((monomial (Equiv.refl (Coord m)) (planeSign m) : GeneralLinear _ F) :
      Matrix (Coord m) (Coord m) F).det = -1 := by
  rw [det_monomial, Equiv.Perm.sign_refl, Finset.prod_eq_single (mid' m)]
  · simp [planeSign]
  · intro b _ hb
    simp [planeSign, hb]
  · simp

theorem planeSign_mem_ofForm (d : Fˣ) :
    monomial (Equiv.refl (Coord m)) (planeSign m) ∈
      UnitaryGroup.ofForm (AlgHom.id F F) (gramUnit m d : Matrix (Coord m) (Coord m) F) := by
  rw [UnitaryGroup.mem_ofForm_iff, AlgHom.coe_id, Matrix.map_id, gramUnit]
  refine monomial_transpose_mul_monomial _ _ _ _ (fun _ => rfl) fun y => ?_
  have hsq : ((planeSign m y : Fˣ) : F) * ((planeSign m y : Fˣ) : F) = 1 := by
    unfold planeSign
    split_ifs <;> simp
  have hp : planeSign m (pairPerm m y) = planeSign m (F := F) y := by
    unfold planeSign
    by_cases h : y = mid' m
    · rw [h, pairPerm_mid']
    · have h2 : pairPerm m y ≠ mid' m := fun e =>
        h (by rw [← pairPerm_pairPerm y, e, pairPerm_mid'])
      rw [ite_eq_right h, ite_eq_right h2]
  rw [hp, hsq, one_mul]
  rfl

omit [NeZero (2 : F)] in
theorem planeSign_mulVec_single {a : Coord m} (h : a ≠ mid' m) :
    ((monomial (Equiv.refl (Coord m)) (planeSign m) : GeneralLinear _ F) :
      Matrix (Coord m) (Coord m) F) *ᵥ Pi.single a 1 = Pi.single a 1 := by
  funext x
  rw [monomial_mulVec_apply, Equiv.refl_symm, Equiv.refl_apply]
  by_cases hx : x = a
  · rw [hx, planeSign, ite_eq_right h, Units.val_one, one_mul]
  · rw [Pi.single_eq_of_ne hx, mul_zero]

variable (m) in
/-- Coordinates for the reduction of isotropic flags in `points m d`. -/
def flagCoordinates (d : Fˣ) :
    IsotropicFlagCoordinates (points m d) F (SplitBC.size .sp (m + 1)) m
      (UnitaryGroup.ringInvo (AlgHom.id F F) involutive_algHom_id) 1 where
  ρ := (points m d).subtype
  B := gramForm m d
  size := by
    simp only [SplitBC.size]
    omega
  axis i hi x := by
    rw [gramForm_single_left d (ne_mid_iff.mpr (by omega)) (ne_mid'_iff.mpr (by omega))]
  invariant g x y := (mem_ofForm_iff_gramForm d g.val).mp g.2.1 x y

end Form

/-! ### The lattice and the chords -/

section Lattice

variable {m : ℕ} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [NeZero (2 : F)] {d : Fˣ} (hd : ∀ r : F, r ^ 2 ≠ d.val)

omit [NeZero (2 : F)] in
include hd in
theorem halfPair_mem {x y : Coord m → F} (hx : x ∈ normVectors m d.val hd)
    (hy : y ∈ normVectors m d.val hd) : halfPair m x y ∈ (valuation F).integer := by
  refine Subring.sum_mem _ fun a _ => ?_
  split_ifs with ha
  · have h1 : a ≠ mid m := ne_mid_iff.mpr (by omega)
    have h2 : a ≠ mid' m := ne_mid'_iff.mpr (by omega)
    exact mul_mem (hx.1 a h1 h2) (hy.1 _ (rev_ne_mid_of_ne h2) (rev_ne_mid'_of_ne h1))
  · exact zero_mem _

theorem gramForm_mem {x y : Coord m → F} (hx : x ∈ normVectors m d.val hd)
    (hy : y ∈ normVectors m d.val hd) : gramForm m d x y ∈ (valuation F).integer := by
  rw [gramForm_eq]
  exact add_mem (add_mem (halfPair_mem hd hx hy) (halfPair_mem hd hy hx))
    (normPlane.pairing_mem d.val hd hx.2 hy.2)

omit [NeZero (2 : F)] in
theorem smul_mem_normVectors {a : F} (ha : a ∈ (valuation F).integer) {x : Coord m → F}
    (hx : x ∈ normVectors m d.val hd) : a • x ∈ normVectors m d.val hd := by
  refine ⟨fun y h h' => ?_, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul]
    exact mul_mem ha (hx.1 y h h')
  · change (a * x (mid m)) ^ 2 - d.val * (a * x (mid' m)) ^ 2 ∈ (valuation F).integer
    rw [show (a * x (mid m)) ^ 2 - d.val * (a * x (mid' m)) ^ 2 =
      a ^ 2 * (x (mid m) ^ 2 - d.val * x (mid' m) ^ 2) by ring]
    exact mul_mem (pow_mem ha 2) hx.2

omit [NeZero (2 : F)] in
theorem single_mem_normVectors {a : Coord m} (h : a ≠ mid m) (h' : a ≠ mid' m) :
    (Pi.single a 1 : Coord m → F) ∈ normVectors m d.val hd := by
  refine ⟨fun y _ _ => ?_, ?_⟩
  · by_cases e : y = a
    · rw [e, Pi.single_eq_same]
      exact one_mem _
    · rw [Pi.single_eq_of_ne e]
      exact zero_mem _
  · change ((Pi.single a 1 : Coord m → F) (mid m)) ^ 2 -
      d.val * ((Pi.single a 1 : Coord m → F) (mid' m)) ^ 2 ∈ (valuation F).integer
    rw [Pi.single_eq_of_ne (Ne.symm h), Pi.single_eq_of_ne (Ne.symm h')]
    simp

/-- A chord whose pairing `B(u, u - t)` is `-1` maps `normVectors` into itself. -/
theorem chordMatrix_mem_normEndomorphisms {u t : Coord m → F}
    (hu : u ∈ normVectors m d.val hd) (ht : t ∈ normVectors m d.val hd)
    (he : gramForm m d u u = gramForm m d t t) (hp : gramForm m d u (u - t) ≠ 0)
    (h1 : gramForm m d u (u - t) = -1) :
    (EpsilonHermitianForm.chordMatrix he hp).val ∈ normEndomorphisms m d.val hd := by
  intro x hx
  rw [EpsilonHermitianForm.chordMatrix_mulVec, EpsilonHermitianForm.chord_apply, h1]
  have hut : u - t ∈ normVectors m d.val hd := sub_mem hu ht
  refine sub_mem hx (smul_mem_normVectors hd ?_ hut)
  exact mul_mem (gramForm_mem hd hx hut) (by rw [inv_neg, inv_one]; exact neg_mem (one_mem _))

variable (m) in
/-- Isometries of the form stabilizing `normVectors` and the first `n` columns' flag. -/
def stepGroup (n : ℕ) : Subgroup (GeneralLinear (SplitBC.size .sp (m + 1)) F) :=
  UnitaryGroup.ofForm (AlgHom.id F F) (gramUnit m d : Matrix (Coord m) (Coord m) F) ⊓
    (normEndomorphisms m d.val hd).units ⊓ initialFlag F _ n

/-- A chord between isotropic vectors of `normVectors` with pairing `1`, agreeing in the
coordinates paired with the first `n` axes, lies in `stepGroup`. -/
theorem chord_mem_stepGroup {n : ℕ} (hn : n ≤ m) {u t : Coord m → F}
    (hu : u ∈ normVectors m d.val hd) (ht : t ∈ normVectors m d.val hd)
    (huu : gramForm m d u u = 0) (htt : gramForm m d t t = 0) (hut : gramForm m d u t = 1)
    (hfix : ∀ j : Coord m, j.val < n → u j.rev = t j.rev) :
    ∃ g ∈ stepGroup m hd n, g.val *ᵥ u = t := by
  have he : gramForm m d u u = gramForm m d t t := huu.trans htt.symm
  have h1 : gramForm m d u (u - t) = -1 := by
    rw [EpsilonHermitianForm.map_sub_right, huu, hut]
    ring
  have hp : gramForm m d u (u - t) ≠ 0 := by
    rw [h1]
    exact neg_ne_zero.mpr one_ne_zero
  refine ⟨EpsilonHermitianForm.chordMatrix he hp, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · refine (mem_ofForm_iff_gramForm d _).mpr fun x y => ?_
    rw [EpsilonHermitianForm.chordMatrix_mulVec, EpsilonHermitianForm.chordMatrix_mulVec]
    exact EpsilonHermitianForm.chordMap_pair he hp x y
  · refine ⟨chordMatrix_mem_normEndomorphisms hd hu ht he hp h1, ?_⟩
    change ((EpsilonHermitianForm.chordMatrix he hp)⁻¹ : GeneralLinear _ F).val ∈
      normEndomorphisms m d.val hd
    rw [EpsilonHermitianForm.chordMatrix_inv]
    have h1' : gramForm m d t (t - u) = -1 := by
      rw [EpsilonHermitianForm.map_sub_right, htt, gramForm_comm, hut]
      ring
    exact chordMatrix_mem_normEndomorphisms hd ht hu _ _ h1'
  · refine mem_initialFlag_iff.mpr fun l j hj hjl => ?_
    have hj1 : j ≠ mid m := ne_mid_iff.mpr (by omega)
    have hj2 : j ≠ mid' m := ne_mid'_iff.mpr (by omega)
    have hcol : (EpsilonHermitianForm.chordMatrix he hp).val *ᵥ Pi.single j 1 = Pi.single j 1 := by
      rw [EpsilonHermitianForm.chordMatrix_mulVec]
      apply EpsilonHermitianForm.chord_fixed
      rw [gramForm_single_left d hj1 hj2, Pi.sub_apply, hfix j hj, sub_self]
    have := congrFun hcol l
    rw [Matrix.mulVec_single_one, Pi.single_eq_of_ne hjl.ne'] at this
    exact this
  · rw [EpsilonHermitianForm.chordMatrix_mulVec, EpsilonHermitianForm.chord_source]

theorem planeSign_mem_stepGroup (n : ℕ) :
    monomial (Equiv.refl (Coord m)) (planeSign m) ∈ stepGroup m hd n := by
  refine ⟨⟨planeSign_mem_ofForm d,
    monomial_mem_units_normEndomorphisms d.val hd isPlaneSigned_planeSign⟩, ?_⟩
  exact mem_initialFlag_iff.mpr fun l j _ hjl => by
    rw [monomial_apply, Equiv.refl_apply, ite_eq_right hjl.ne']

/-- Normalization of an isotropic vector by a coordinate of largest valuation off the
binary plane. -/
theorem exists_normalized {n : ℕ} {z : Coord m → F} (hz : z ≠ 0) (hzz : gramForm m d z z = 0)
    (hvan : ∀ j : Coord m, j.val < n → z j = 0 ∧ z j.rev = 0) :
    ∃ p : Coord m, p ≠ mid m ∧ p ≠ mid' m ∧ n ≤ p.val ∧ n ≤ p.rev.val ∧ z p ≠ 0 ∧
      (z p)⁻¹ • z ∈ normVectors m d.val hd := by
  classical
  set O := Finset.univ.filter (fun a : Coord m => a ≠ mid m ∧ a ≠ mid' m) with hO
  have hmemO : ∀ a, a ∈ O ↔ a ≠ mid m ∧ a ≠ mid' m := fun a => by simp [hO]
  have hex : ∃ q ∈ O, z q ≠ 0 := by
    by_contra! h
    have hoff : ∀ a, a ≠ mid m → a ≠ mid' m → z a = 0 :=
      fun a h1 h2 => h a ((hmemO a).mpr ⟨h1, h2⟩)
    have hhalf : halfPair m z z = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      split_ifs with ha
      · rw [hoff a (ne_mid_iff.mpr (by omega)) (ne_mid'_iff.mpr (by omega)), zero_mul]
      · rfl
    rw [gramForm_self, hhalf, zero_add] at hzz
    have h2 : z (mid m) ^ 2 = d.val * z (mid' m) ^ 2 := by
      have := (mul_eq_zero.mp hzz).resolve_left two_ne_zero
      linear_combination this
    have h3 : z (mid' m) = 0 := by
      by_contra h3
      apply hd (z (mid m) / z (mid' m))
      rw [div_pow, h2]
      field_simp
    have h4 : z (mid m) = 0 := by
      rw [h3] at h2
      simpa using h2
    apply hz
    funext a
    by_cases h1 : a = mid m
    · rw [h1, h4]
      rfl
    by_cases h1' : a = mid' m
    · rw [h1', h3]
      rfl
    exact hoff a h1 h1'
  obtain ⟨q, hqO, hq⟩ := hex
  obtain ⟨p, hpO, hmax⟩ := O.exists_max_image (fun a => valuation F (z a)) ⟨q, hqO⟩
  have hpO' := (hmemO p).mp hpO
  have hp0 : z p ≠ 0 := by
    intro h0
    have h1 := hmax q hqO
    simp only [h0, map_zero] at h1
    exact hq ((valuation F).zero_iff.mp (le_antisymm h1 zero_le))
  have hpr := val_rev_coord p
  refine ⟨p, hpO'.1, hpO'.2, ?_, ?_, hp0, ?_⟩
  · by_contra h
    exact hp0 (hvan p (by omega)).1
  · by_contra h
    have := (hvan p.rev (by omega)).2
    rw [Fin.rev_rev] at this
    exact hp0 this
  · have hint : ∀ a, a ≠ mid m → a ≠ mid' m → (z p)⁻¹ * z a ∈ (valuation F).integer := by
      intro a h1 h2
      change valuation F ((z p)⁻¹ * z a) ≤ 1
      rw [map_mul, map_inv₀]
      exact inv_mul_le_one_of_le₀ (hmax a ((hmemO a).mpr ⟨h1, h2⟩)) zero_le
    refine ⟨fun a h1 h2 => hint a h1 h2, ?_⟩
    have hvv : gramForm m d ((z p)⁻¹ • z) ((z p)⁻¹ • z) = 0 := by
      rw [EpsilonHermitianForm.map_smul_left, EpsilonHermitianForm.map_smul_right, hzz]
      simp
    rw [gramForm_self] at hvv
    have hplane : ((z p)⁻¹ • z) (mid m) ^ 2 - d.val * ((z p)⁻¹ • z) (mid' m) ^ 2 =
        -halfPair m ((z p)⁻¹ • z) ((z p)⁻¹ • z) := by
      have := (mul_eq_zero.mp hvv).resolve_left two_ne_zero
      linear_combination this
    change ((z p)⁻¹ • z) (mid m) ^ 2 - d.val * ((z p)⁻¹ • z) (mid' m) ^ 2 ∈
      (valuation F).integer
    rw [hplane]
    refine neg_mem (Subring.sum_mem _ fun a _ => ?_)
    split_ifs with ha
    · have h1 : a ≠ mid m := ne_mid_iff.mpr (by omega)
      have h2 : a ≠ mid' m := ne_mid'_iff.mpr (by omega)
      exact mul_mem (hint a h1 h2) (hint _ (rev_ne_mid_of_ne h2) (rev_ne_mid'_of_ne h1))
    · exact zero_mem _

theorem stepGroup_trans {n : ℕ} {x y w : Coord m → F}
    (h₁ : ∃ g ∈ stepGroup m hd n, g.val *ᵥ x = y) (h₂ : ∃ g ∈ stepGroup m hd n, g.val *ᵥ y = w) :
    ∃ g ∈ stepGroup m hd n, g.val *ᵥ x = w := by
  obtain ⟨g, hg, hgx⟩ := h₁
  obtain ⟨g', hg', hgy⟩ := h₂
  exact ⟨g' * g, mul_mem hg' hg, by rw [Units.val_mul, ← Matrix.mulVec_mulVec, hgx, hgy]⟩

/-- An isotropic vector of `normVectors` with coordinate `1` at an axis `p` between the axis
`i` and its partner, vanishing at the partners of the first `i` axes, is moved to the
coordinate line of `i` by `stepGroup`, through at most three chords. -/
theorem exists_move {i : Coord m} (hi : i.val < m) {v : Coord m → F} {p : Coord m}
    (hv : v ∈ normVectors m d.val hd) (hvv : gramForm m d v v = 0) (hp : p ≠ mid m)
    (hp' : p ≠ mid' m) (hvp : v p = 1) (hip : i.val ≤ p.val) (hip' : i.val ≤ p.rev.val)
    (hvan : ∀ j : Coord m, j.val < i.val → v j.rev = 0) :
    ∃ g ∈ stepGroup m hd i.val, g.val *ᵥ v = Pi.single i 1 := by
  have hn : i.val ≤ m := hi.le
  have hri := val_rev_coord i
  have hrp := val_rev_coord p
  have hpl := val_lt_coord p
  have hpv := ne_mid_iff.mp hp
  have hpv' := ne_mid'_iff.mp hp'
  have hi1 : i ≠ mid m := ne_mid_iff.mpr (by omega)
  have hi2 : i ≠ mid' m := ne_mid'_iff.mpr (by omega)
  have hri1 : i.rev ≠ mid m := rev_ne_mid_of_ne hi2
  have hri2 : i.rev ≠ mid' m := rev_ne_mid'_of_ne hi1
  have hrp1 : p.rev ≠ mid m := rev_ne_mid_of_ne hp'
  have hrp2 : p.rev ≠ mid' m := rev_ne_mid'_of_ne hp
  have hii : i.rev ≠ i := Fin.ne_of_val_ne (by omega)
  have hpp : p.rev ≠ p := Fin.ne_of_val_ne (by omega)
  have hsv : ∀ a : Coord m, i.val ≤ a.rev.val → ∀ j : Coord m, j.val < i.val →
      (Pi.single a 1 : Coord m → F) j.rev = 0 := by
    intro a ha j hj
    have := val_rev_coord j
    have := val_rev_coord a
    have := val_lt_coord a
    exact Pi.single_eq_of_ne (Fin.ne_of_val_ne (by omega)) _
  have hiso : ∀ a : Coord m, a ≠ mid m → a ≠ mid' m →
      gramForm m d (Pi.single a 1) (Pi.single a 1) = 0 := by
    intro a h1 h2
    have := val_rev_coord a
    have := val_lt_coord a
    have := ne_mid_iff.mp h1
    have := ne_mid'_iff.mp h2
    rw [gramForm_single_left d h1 h2]
    exact Pi.single_eq_of_ne (Fin.ne_of_val_ne (by omega)) _
  have hsi := single_mem_normVectors hd (F := F) hi1 hi2
  have hsri := single_mem_normVectors hd (F := F) hri1 hri2
  have hsrp := single_mem_normVectors hd (F := F) hrp1 hrp2
  by_cases hA : p = i.rev
  · refine chord_mem_stepGroup hd hn hv hsi hvv (hiso i hi1 hi2) ?_ ?_
    · rw [gramForm_single_right d hi1 hi2, ← hA, hvp]
    · intro j hj
      rw [hvan j hj, hsv i (by omega) j hj]
  by_cases hB : p = i
  · refine stepGroup_trans hd
      (chord_mem_stepGroup hd hn hv hsri hvv (hiso _ hri1 hri2) ?_ ?_)
      (chord_mem_stepGroup hd hn hsri hsi (hiso _ hri1 hri2) (hiso i hi1 hi2) ?_ ?_)
    · rw [gramForm_single_right d hri1 hri2, Fin.rev_rev, ← hB, hvp]
    · intro j hj
      rw [hvan j hj, hsv _ (by rw [Fin.rev_rev]) j hj]
    · rw [gramForm_single_right d hi1 hi2, Pi.single_eq_same]
    · intro j hj
      rw [hsv _ (by rw [Fin.rev_rev]) j hj, hsv i (by omega) j hj]
  have hpi : p.rev ≠ i.rev := fun e => hB (Fin.rev_injective e)
  have hsp := single_mem_normVectors hd (F := F) hp hp'
  have hwmem : (Pi.single p 1 + Pi.single i.rev 1 : Coord m → F) ∈ normVectors m d.val hd :=
    add_mem hsp hsri
  have hww : gramForm m d (Pi.single p 1 + Pi.single i.rev 1 : Coord m → F)
      (Pi.single p 1 + Pi.single i.rev 1) = 0 := by
    rw [EpsilonHermitianForm.map_add_left, gramForm_single_left d hp hp',
      gramForm_single_left d hri1 hri2, Fin.rev_rev]
    simp [hpp, hpi, Ne.symm hB, hii.symm]
  refine stepGroup_trans hd (stepGroup_trans hd
      (chord_mem_stepGroup hd hn hv hsrp hvv (hiso _ hrp1 hrp2) ?_ ?_)
      (chord_mem_stepGroup hd hn hsrp hwmem (hiso _ hrp1 hrp2) hww ?_ ?_))
    (chord_mem_stepGroup hd hn hwmem hsi hww (hiso i hi1 hi2) ?_ ?_)
  · rw [gramForm_single_right d hrp1 hrp2, Fin.rev_rev, hvp]
  · intro j hj
    rw [hvan j hj, hsv _ (by rw [Fin.rev_rev]; omega) j hj]
  · rw [gramForm_single_left d hrp1 hrp2, Fin.rev_rev]
    simp [hA]
  · intro j hj
    rw [hsv _ (by rw [Fin.rev_rev]; omega) j hj, Pi.add_apply, hsv p hip' j hj,
      hsv _ (by rw [Fin.rev_rev]) j hj, add_zero]
  · rw [gramForm_single_right d hi1 hi2]
    simp [Ne.symm hA]
  · intro j hj
    rw [Pi.add_apply, hsv p hip' j hj, hsv _ (by rw [Fin.rev_rev]) j hj, add_zero,
      hsv i (by omega) j hj]

/-- One step of the flag reduction by the stabilizer of `normVectors`. -/
theorem reducesLines :
    (flagCoordinates m d).ReducesLines
      ((normEndomorphisms m d.val hd).units.comap (points m d).subtype) := by
  intro i hi z hz hzz hvan
  have hzz' : gramForm m d z z = 0 := hzz
  obtain ⟨p, hp, hp', hip, hip', hp0, hvmem⟩ :=
    exists_normalized hd (n := i.val) hz hzz' fun j hj => hvan j hj
  have hvp : ((z p)⁻¹ • z) p = 1 := by
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hp0]
  have hvan' : ∀ j : Coord m, j.val < i.val → ((z p)⁻¹ • z) j.rev = 0 := fun j hj => by
    rw [Pi.smul_apply, (hvan j hj).2, smul_zero]
  have hvv : gramForm m d ((z p)⁻¹ • z) ((z p)⁻¹ • z) = 0 := by
    rw [EpsilonHermitianForm.map_smul_left, EpsilonHermitianForm.map_smul_right, hzz']
    simp
  obtain ⟨g, hg, hgv⟩ := exists_move hd hi hvmem hvv hp hp' hvp hip hip' hvan'
  obtain ⟨k, hk, hdet, hkv⟩ : ∃ k ∈ stepGroup m hd i.val, k.val.det = 1 ∧
      k.val *ᵥ ((z p)⁻¹ • z) = Pi.single i 1 := by
    rcases det_eq_one_or_of_mem_ofForm d hg.1.1 with h1 | h1
    · exact ⟨g, hg, h1, hgv⟩
    · refine ⟨monomial (Equiv.refl _) (planeSign m) * g,
        mul_mem (planeSign_mem_stepGroup hd _) hg, ?_, ?_⟩
      · rw [Units.val_mul, Matrix.det_mul, det_planeSign, h1]
        ring
      · rw [Units.val_mul, ← Matrix.mulVec_mulVec, hgv,
          planeSign_mulVec_single (ne_mid'_iff.mpr (by omega))]
  have hdk : k ∈ (determinant : GeneralLinear (SplitBC.size .sp (m + 1)) F →* Fˣ).ker := by
    rw [MonoidHom.mem_ker]
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply, hdet]
    rfl
  refine ⟨⟨⟨k, Subgroup.mem_inf.mpr ⟨hk.1.1, hdk⟩⟩, hk.1.2⟩, hk.2, fun j hij => ?_⟩
  change (k.val *ᵥ z) j = 0
  have hzv : z = z p • ((z p)⁻¹ • z) := by rw [smul_smul, mul_inv_cancel₀ hp0, one_smul]
  rw [hzv, Matrix.mulVec_smul, hkv, Pi.smul_apply, Pi.single_eq_of_ne hij.ne' _, smul_zero]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero (2 : F)] in
/-- If `d` is integral and the norm form `x ^ 2 - d * y ^ 2` has no zero modulo the maximal
ideal at an integral pair other than one with both coordinates in the maximal ideal, then the
norm-integral pairs of the binary plane are exactly the integral pairs. -/
theorem normPlane_iff_of_residue (hdO : d.val ∈ (valuation F).integer)
    (hres : ∀ x y : F, x ∈ (valuation F).integer → y ∈ (valuation F).integer →
      valuation F (x ^ 2 - d.val * y ^ 2) < 1 → valuation F x < 1 ∧ valuation F y < 1)
    (x y : F) :
    (x, y) ∈ normPlane d.val ↔ x ∈ (valuation F).integer ∧ y ∈ (valuation F).integer := by
  constructor
  · intro h
    change valuation F (x ^ 2 - d.val * y ^ 2) ≤ 1 at h
    obtain ⟨t, ht, hxt, hyt⟩ : ∃ t, (t = x ∨ t = y) ∧ valuation F x ≤ valuation F t ∧
        valuation F y ≤ valuation F t := by
      rcases le_total (valuation F x) (valuation F y) with hxy | hxy
      · exact ⟨y, Or.inr rfl, hxy, le_rfl⟩
      · exact ⟨x, Or.inl rfl, le_rfl, hxy⟩
    by_cases h1 : valuation F t ≤ 1
    · exact ⟨hxt.trans h1, hyt.trans h1⟩
    exfalso
    have h1' : 1 < valuation F t := lt_of_not_ge h1
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [map_zero] at h1'
      exact absurd h1' (not_lt.mpr zero_le)
    have hx' : x / t ∈ (valuation F).integer := by
      change valuation F (x / t) ≤ 1
      rw [map_div₀]
      exact div_le_one_of_le₀ hxt zero_le
    have hy' : y / t ∈ (valuation F).integer := by
      change valuation F (y / t) ≤ 1
      rw [map_div₀]
      exact div_le_one_of_le₀ hyt zero_le
    have hsmall : valuation F ((x / t) ^ 2 - d.val * (y / t) ^ 2) < 1 := by
      have e : (x / t) ^ 2 - d.val * (y / t) ^ 2 = (x ^ 2 - d.val * y ^ 2) * (t ^ 2)⁻¹ := by
        field_simp
      rw [e, map_mul, map_inv₀, map_pow]
      have hpos : 1 < valuation F t ^ 2 := one_lt_pow₀ h1' two_ne_zero
      calc valuation F (x ^ 2 - d.val * y ^ 2) * (valuation F t ^ 2)⁻¹
          ≤ 1 * (valuation F t ^ 2)⁻¹ := mul_le_mul_left h (valuation F t ^ 2)⁻¹
        _ < 1 := by
          rw [one_mul]
          exact inv_lt_one_of_one_lt₀ hpos
    obtain ⟨hxs, hys⟩ := hres _ _ hx' hy' hsmall
    rcases ht with rfl | rfl
    · rw [div_self ht0, map_one] at hxs
      exact lt_irrefl _ hxs
    · rw [div_self ht0, map_one] at hys
      exact lt_irrefl _ hys
  · rintro ⟨hx, hy⟩
    exact sub_mem (pow_mem hx 2) (mul_mem hdO (pow_mem hy 2))

omit [NeZero (2 : F)] in
/-- If the norm-integral pairs of the binary plane are exactly the integral pairs, then
`normVectors` is the lattice of integral vectors. -/
theorem mem_normVectors_iff_of_normPlane
    (hplane : ∀ x y : F, (x, y) ∈ normPlane d.val ↔
      x ∈ (valuation F).integer ∧ y ∈ (valuation F).integer) (v : Coord m → F) :
    v ∈ normVectors m d.val hd ↔ ∀ y, v y ∈ (valuation F).integer := by
  rw [mem_normVectors, hplane]
  constructor
  · rintro ⟨hoff, hm, hm'⟩ y
    by_cases h : y = mid m
    · rw [h]
      exact hm
    by_cases h' : y = mid' m
    · rw [h']
      exact hm'
    exact hoff y h h'
  · intro h
    exact ⟨fun y _ _ => h y, h _, h _⟩

omit [NeZero (2 : F)] in
/-- If the norm-integral pairs of the binary plane are exactly the integral pairs, then a
matrix maps `normVectors` into itself exactly when its entries are integral. -/
theorem mem_normEndomorphisms_iff_of_normPlane
    (hplane : ∀ x y : F, (x, y) ∈ normPlane d.val ↔
      x ∈ (valuation F).integer ∧ y ∈ (valuation F).integer)
    (X : Matrix (Coord m) (Coord m) F) :
    X ∈ normEndomorphisms m d.val hd ↔ ∀ i j, X i j ∈ (valuation F).integer := by
  have hL := mem_normVectors_iff_of_normPlane (m := m) hd hplane
  constructor
  · intro hX i j
    have hs : (Pi.single j 1 : Coord m → F) ∈ normVectors m d.val hd := by
      refine (hL _).mpr fun y => ?_
      by_cases e : y = j
      · rw [e, Pi.single_eq_same]
        exact one_mem _
      · rw [Pi.single_eq_of_ne e]
        exact zero_mem _
    have := (hL _).mp (hX _ hs) i
    rwa [Matrix.mulVec_single_one, Matrix.col_apply] at this
  · intro hX v hv
    refine (hL _).mpr fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact Subring.sum_mem _ fun j _ => mul_mem (hX i j) ((hL v).mp hv j)

end Lattice

/-! ### The standard parabolic and the decomposition -/

section Padic

open scoped PadicPoints

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}

/-- The entrywise test of the flag reduction for the standard parabolic of a flag: without
wing it is block upper triangular for the labels of its cuts, and the two plane coordinates
share the label zero. -/
theorem mem_standardParabolic (hd : ∀ r : F.Carrier, r ^ 2 ≠ d.val) (s : StandardFlag m d)
    (g : points m d)
    (hg : ∀ i j : Coord m, j < i → j.val < m ∨ i.rev.val < m → g.val.val i j = 0) :
    g ∈ (standardParabolic F s).P := by
  rcases s with ⟨c, _ | r⟩
  swap
  · exact absurd r.2 (hd r.1)
  simp only [standardParabolic, Subgroup.mem_comap, Subgroup.coe_subtype,
    Aubert.General.mem_conjugateSubgroup]
  have hb : basis (⟨c, none⟩ : StandardFlag m d) = (1 : GeneralLinear _ F.Carrier) := rfl
  have hc : cells (⟨c, none⟩ : StandardFlag m d) = c.widen := rfl
  rw [hb, hc, inv_one, one_mul, mul_one,
    mem_parabolic_iff F.Carrier (SplitBC.cutLabel_monotone c.widen)]
  intro x y hxy
  have hyx : y < x := by
    by_contra h
    exact absurd (SplitBC.cutLabel_monotone c.widen (not_lt.mp h)) (not_le.mpr hxy)
  refine hg x y hyx ?_
  by_contra h
  push Not at h
  have hx := val_rev_coord x
  have hxl := val_lt_coord x
  have hyx' : y.val < x.val := hyx
  have hy : y = mid m := Fin.ext (by rw [val_mid]; omega)
  have hx' : x = mid' m := Fin.ext (by rw [val_mid']; omega)
  rw [hy, hx', cutLabel_widen_mid, cutLabel_widen_mid'] at hxy
  exact lt_irrefl _ hxy

/-- For a discriminant without square root, the stabilizer `normModel` of `normVectors` is a
compact model for every standard flag. -/
theorem compactModel_normModel (hd : ∀ r : F.Carrier, r ^ 2 ≠ d.val) (s : StandardFlag m d) :
    (jacquetCell F s).CompactModel (standardParabolic F s) (normModel F m hd) :=
  ⟨isCompact_normModel F m hd, isOpen_normModel F m hd, long_mem_normModel F hd s, fun g =>
    (reducesLines hd).factor_of_entries (P := (standardParabolic F s).P)
      (fun g hg => mem_standardParabolic F hd s g hg) g⟩

/-- If the norm-integral pairs of the binary plane are exactly the integral pairs, then
`normModel` is the integral model of every standard flag. -/
theorem normModel_eq_integralModel (hd : ∀ r : F.Carrier, r ^ 2 ≠ d.val)
    (hplane : ∀ x y : F.Carrier, (x, y) ∈ normPlane d.val ↔
      x ∈ (valuation F.Carrier).integer ∧ y ∈ (valuation F.Carrier).integer)
    (s : StandardFlag m d) : normModel F m hd = integralModel F s := by
  rcases s with ⟨c, _ | r⟩
  swap
  · exact absurd r.2 (hd r.1)
  have hb : basis (⟨c, none⟩ : StandardFlag m d) = (1 : GeneralLinear _ F.Carrier) := rfl
  ext g
  rw [normModel, integralModel, Subgroup.mem_comap, Subgroup.mem_comap,
    Aubert.General.mem_conjugateSubgroup, hb, inv_one, one_mul, mul_one,
    GeneralLinearGroup.mem_integralSubgroup, Submonoid.mem_units_iff,
    mem_normEndomorphisms_iff_of_normPlane hd hplane,
    mem_normEndomorphisms_iff_of_normPlane hd hplane]

/-- If the norm-integral pairs of the binary plane are exactly the integral pairs, the
integral model `integralModel F s` is a compact model for the standard flag `s`. -/
theorem compactModel_integralModel (hd : ∀ r : F.Carrier, r ^ 2 ≠ d.val)
    (hplane : ∀ x y : F.Carrier, (x, y) ∈ normPlane d.val ↔
      x ∈ (valuation F.Carrier).integer ∧ y ∈ (valuation F.Carrier).integer)
    (s : StandardFlag m d) :
    (jacquetCell F s).CompactModel (standardParabolic F s) (integralModel F s) := by
  rw [← normModel_eq_integralModel F hd hplane s]
  exact compactModel_normModel F hd s

/-- If `d` is integral and `x ^ 2 - d * y ^ 2` has no zero modulo the maximal ideal at an
integral pair not lying in the maximal ideal, the integral model `integralModel F s` is a
compact model for the standard flag `s`. -/
theorem compactModel_integralModel_of_residue (hd : ∀ r : F.Carrier, r ^ 2 ≠ d.val)
    (hdO : d.val ∈ (valuation F.Carrier).integer)
    (hres : ∀ x y : F.Carrier, x ∈ (valuation F.Carrier).integer →
      y ∈ (valuation F.Carrier).integer →
      valuation F.Carrier (x ^ 2 - d.val * y ^ 2) < 1 →
        valuation F.Carrier x < 1 ∧ valuation F.Carrier y < 1)
    (s : StandardFlag m d) :
    (jacquetCell F s).CompactModel (standardParabolic F s) (integralModel F s) :=
  compactModel_integralModel F hd (normPlane_iff_of_residue hdO hres) s

/-- For a discriminant without square root, the stabilizer `normModel` of `normVectors` is a
compact model for every standard flag. -/
theorem nonsplitIwasawa : NonsplitIwasawaStatement.{u} := by
  intro p _ F m d hd s
  exact ⟨normModel F m hd, compactModel_normModel F hd s⟩

end Padic

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
