import Langlands.Endoscopy.Classical.ClassicalIwasawaStatement
import Langlands.Endoscopy.Classical.SplitBCOpenCellProof
import Langlands.Endoscopy.Classical.IsotropicFlagReduction
import Langlands.Endoscopy.Classical.SplitBCOddLattice
import Langlands.LinearAlgebra.EpsilonHermitian.Chord
import Langlands.Group.Unitary.EpsilonForm

/-! # Iwasawa decomposition for split `Sp_{2n}` and `SO_{2n+1}`

`iwasawaStatement` proves `SplitBC.IwasawaStatement`: the stabilizer `integralModel F b n` of the
lattice `latticeScale b F · 𝒪ᴺ` is a compact model for every standard parabolic. The
factorization reduces, by `IsotropicFlagCoordinates.ReducesLines.factor_of_entries`, to moving
one isotropic vector at a time onto a coordinate line by lattice-preserving chords of the form,
corrected to determinant one by the middle sign change for `SO_{2n+1}`.
-/

noncomputable section

namespace Langlands.Endoscopy.SplitBC

open GeneralLinear SelfDualBlocks ValuativeRel
open scoped _root_.Matrix

universe u

section Form

variable (b : Family) (n : ℕ) (F : Type u) [Field F]

/-- The sign of the Gram matrix: `-1` for the alternating matrix of `Sp_{2n}` and `1` for the
symmetric matrix of `SO_{2n+1}`. -/
def formSign : ℤˣ := if b = .sp then -1 else 1

theorem id_involutive : Function.Involutive (AlgHom.id F F) := fun _ => rfl

theorem gram_swap (i j : Index b n) :
    gram b n F j i = ((formSign b : ℤ) : F) * (AlgHom.id F F) (gram b n F i j) := by
  rw [gram_eq]
  simp only [Matrix.of_apply, AlgHom.id_apply]
  by_cases h : j = i.rev
  · subst h
    rw [ite_eq_left (Fin.rev_rev i).symm, ite_eq_left rfl]
    have hr := Fin.val_rev i
    have hi := i.isLt
    cases b
    · have hs : size .sp n = 2 * n := rfl
      simp only [gramSign, formSign, true_and, ite_true]
      split_ifs with h1 h2 h2 <;> first | (exfalso; omega) | (push_cast; ring)
    · simp [gramSign, formSign]
  · rw [ite_eq_right (fun h' => h (by rw [h', Fin.rev_rev])), ite_eq_right h, mul_zero]

/-- The form `B(x, y) = x ⬝ᵥ (J *ᵥ y)` of the Gram matrix `J = gram b n F`. -/
def form : EpsilonHermitianForm (UnitaryGroup.ringInvo (AlgHom.id F F) (id_involutive F))
    (formSign b) (Index b n → F) :=
  UnitaryGroup.epsilonFormOf (AlgHom.id F F) (id_involutive F) (formSign b) (gram b n F)
    (gram_swap b n F)

variable {b n F}

theorem form_apply (x y : Index b n → F) : form b n F x y = x ⬝ᵥ (gram b n F *ᵥ y) := rfl

theorem form_eq_sum (x y : Index b n → F) :
    form b n F x y = ∑ a, x a * ((gramSign b n F a : F) * y a.rev) := by
  rw [form_apply, gram_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp [Matrix.mulVec, dotProduct, ite_mul]

theorem form_single_right (x : Index b n → F) (c : Index b n) (s : F) :
    form b n F x (Pi.single c s) = x c.rev * (gramSign b n F c.rev : F) * s := by
  rw [form_eq_sum, Finset.sum_eq_single c.rev]
  · rw [Fin.rev_rev, Pi.single_eq_same, mul_assoc]
  · intro a _ ha
    have : a.rev ≠ c := fun h => ha (by rw [← h, Fin.rev_rev])
    rw [Pi.single_eq_of_ne this, mul_zero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem form_single_left (c : Index b n) (s : F) (y : Index b n → F) :
    form b n F (Pi.single c s) y = s * (gramSign b n F c : F) * y c.rev := by
  rw [form_eq_sum, Finset.sum_eq_single c]
  · rw [Pi.single_eq_same, mul_assoc]
  · intro a _ ha
    rw [Pi.single_eq_of_ne ha, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem form_swap (x y : Index b n → F) :
    form b n F y x = ((formSign b : ℤ) : F) * form b n F x y := by
  rw [(form b n F).conj_swap, UnitaryGroup.conj_ringInvo, AlgHom.id_apply]

theorem ne_rev_of_lt {a : Index b n} (h : (a : ℕ) < n) : a ≠ a.rev := by
  intro h'
  have := congrArg Fin.val h'
  rw [Fin.val_rev] at this
  have := two_mul_le_size b n
  omega

theorem ne_rev_of_gt {a : Index b n} (h : n < (a : ℕ)) : a ≠ a.rev := by
  intro h'
  have := congrArg Fin.val h'
  rw [Fin.val_rev] at this
  have hs : size b n ≤ 2 * n + 1 := by cases b <;> simp [size]
  have := a.isLt
  omega

end Form

section Lattice

variable {b : Family} {n : ℕ} {F : Type u} [Field F] [ValuativeRel F]

theorem valuation_gramSign (x : Index b n) : valuation F (gramSign b n F x : F) = 1 := by
  unfold gramSign
  split_ifs <;> simp

theorem valuation_formSign : valuation F ((formSign b : ℤ) : F) = 1 := by
  unfold formSign
  split_ifs <;> simp

variable [NeZero (2 : F)]

variable (b n F) in
/-- The diagonal entries of `latticeScale b F`. -/
def scale (x : Index b n) : Fˣ := if n < (x : ℕ) then pinScale b F else 1

variable (b n F) in
/-- The lattice `latticeScale b F · Oᴺ` whose stabilizer is the integral model. -/
abbrev modelLattice : Submodule (valuation F).integer (Index b n → F) :=
  scaledLattice (valuation F).integer (latticeScale b F)

theorem mem_modelLattice_iff {v : Index b n → F} :
    v ∈ modelLattice b n F ↔ ∀ x, (scale b n F x : F)⁻¹ * v x ∈ (valuation F).integer := by
  rw [modelLattice, mem_scaledLattice]
  simp only [latticeScale_inv_mulVec_apply, scale, Units.val_inv_eq_inv_val]

omit [ValuativeRel F] in
theorem scale_of_le {x : Index b n} (h : (x : ℕ) ≤ n) : scale b n F x = 1 := by
  rw [scale, ite_eq_right (by omega)]

omit [ValuativeRel F] in
theorem scale_mul_rev (a : Index b n) (ha : a ≠ a.rev) :
    (scale b n F a : F) * scale b n F a.rev = pinScale b F := by
  cases b
  · simp [scale, pinScale]
  · have h1 := val_rev_oddSO a
    have h2 := val_lt_size_oddSO a
    have hne : (a : ℕ) ≠ n := fun h => ha (Fin.ext (by rw [h1]; omega))
    unfold scale
    split_ifs with h3 h4 h4 <;> first | omega | simp

/-- `B(x, y) / κ` is integral for `x, y` in the lattice and `y` isotropic. -/
theorem half_form_mem {x y : Index b n → F} (hx : x ∈ modelLattice b n F)
    (hy : y ∈ modelLattice b n F) (hyy : form b n F y y = 0) :
    (pinScale b F : F)⁻¹ * form b n F x y ∈ (valuation F).integer := by
  cases b with
  | sp =>
    have hp : (pinScale .sp F : F) = 1 := by simp [pinScale]
    rw [hp, inv_one, one_mul, form_eq_sum]
    have hs : ∀ v ∈ modelLattice .sp n F, ∀ a, v a ∈ (valuation F).integer := by
      intro v hv a
      have := (mem_modelLattice_iff.mp hv) a
      simpa [scale, pinScale] using this
    refine Subring.sum_mem _ fun a _ =>
      Subring.mul_mem _ (hs x hx a) (Subring.mul_mem _ ?_ (hs y hy _))
    rw [Valuation.mem_integer_iff, valuation_gramSign]
  | oddSO =>
    have hp : (pinScale .oddSO F : F) = 2 := by simp [pinScale]
    rw [hp, form_apply]
    exact half_pairing_mem_of_isotropic hx hy (by rwa [form_apply] at hyy)

theorem mem_modelLattice_of_isotropic {v : Index b n → F} (hv : form b n F v v = 0)
    (h : ∀ a : Index b n, a ≠ a.rev → (scale b n F a : F)⁻¹ * v a ∈ (valuation F).integer) :
    v ∈ modelLattice b n F := by
  cases b with
  | sp =>
    refine mem_modelLattice_iff.mpr fun a => h a ?_
    intro ha
    have := congrArg Fin.val ha
    rw [Fin.val_rev] at this
    have := a.isLt
    simp only [size] at *
    omega
  | oddSO =>
    refine mem_oddLattice_of_isotropic (fun i hi => ?_) (fun i hi => ?_)
      (by rwa [form_apply] at hv)
    · have := h i (ne_rev_of_lt hi)
      rwa [scale_of_le hi.le, Units.val_one, inv_one, one_mul] at this
    · have := h i (ne_rev_of_gt hi)
      rwa [scale, ite_eq_left hi, show ((pinScale .oddSO F : Fˣ) : F) = 2 by simp [pinScale]] at this

omit [ValuativeRel F] [NeZero (2 : F)] in
theorem exists_ne_rev {z : Index b n → F} (hz : z ≠ 0) (hzz : form b n F z z = 0) :
    ∃ a : Index b n, a ≠ a.rev ∧ z a ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hz
  cases b with
  | sp =>
    funext a
    refine hcon a fun ha => ?_
    have := congrArg Fin.val ha
    rw [Fin.val_rev] at this
    have := a.isLt
    simp only [size] at *
    omega
  | oddSO =>
    have hmid : ∀ a : Index .oddSO n, a ≠ oddMid n → a ≠ a.rev := by
      intro a ha h
      apply ha
      ext
      have := congrArg Fin.val h
      rw [val_rev_oddSO] at this
      rw [val_oddMid]
      omega
    have hm : z (oddMid n) = 0 := by
      rw [form_eq_sum, Finset.sum_eq_single (oddMid n)] at hzz
      · rw [rev_oddMid] at hzz
        simpa [gramSign] using hzz
      · intro a _ ha
        rw [hcon a (hmid a ha), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    funext a
    by_cases ha : a = oddMid n
    · rw [ha]
      exact hm
    · exact hcon a (hmid a ha)

/-- The ratio of pairings of a chord between isotropic lattice vectors `u` and `t` with
`B(u, t) / κ` a unit is integral on the lattice. -/
theorem form_ratio_mem {u t x : Index b n → F} (hu : u ∈ modelLattice b n F)
    (ht : t ∈ modelLattice b n F) (huu : form b n F u u = 0) (htt : form b n F t t = 0)
    (hut : valuation F ((pinScale b F : F)⁻¹ * form b n F u t) = 1)
    (hx : x ∈ modelLattice b n F) :
    form b n F x (u - t) * (form b n F u (u - t))⁻¹ ∈ (valuation F).integer := by
  have hκ : (pinScale b F : F) ≠ 0 := Units.ne_zero _
  have hB : form b n F u t ≠ 0 := by
    intro h
    rw [h, mul_zero, map_zero] at hut
    exact zero_ne_one hut
  have heq : form b n F x (u - t) * (form b n F u (u - t))⁻¹ =
      ((pinScale b F : F)⁻¹ * form b n F x u - (pinScale b F : F)⁻¹ * form b n F x t) *
        (-((pinScale b F : F)⁻¹ * form b n F u t))⁻¹ := by
    rw [(form b n F).map_sub_right, (form b n F).map_sub_right, huu]
    field_simp
    ring
  rw [heq]
  refine Subring.mul_mem _ (Subring.sub_mem _ (half_form_mem hx hu huu)
    (half_form_mem hx ht htt)) ?_
  rw [Valuation.mem_integer_iff, map_inv₀, Valuation.map_neg, hut, inv_one]

variable (b n F) in
/-- Isometries of the form stabilizing the lattice, fixing the first `i` coordinate vectors
and carrying `u` to `t`. -/
def Carries (i : Index b n) (u t : Index b n → F) : Prop :=
  ∃ g : GeneralLinear (size b n) F, g ∈ UnitaryGroup.ofForm (AlgHom.id F F) (gram b n F) ∧
    (∀ x, (g : Mat b n F) *ᵥ x ∈ modelLattice b n F ↔ x ∈ modelLattice b n F) ∧
    (∀ j : Index b n, j < i → (g : Mat b n F) *ᵥ Pi.single j 1 = Pi.single j 1) ∧
    (g : Mat b n F) *ᵥ u = t

theorem Carries.trans {i : Index b n} {u t w : Index b n → F} (h₁ : Carries b n F i u t)
    (h₂ : Carries b n F i t w) : Carries b n F i u w := by
  obtain ⟨g₁, h1O, h1L, h1f, h1u⟩ := h₁
  obtain ⟨g₂, h2O, h2L, h2f, h2u⟩ := h₂
  refine ⟨g₂ * g₁, Subgroup.mul_mem _ h2O h1O, fun x => ?_, fun j hj => ?_, ?_⟩
  · rw [Units.val_mul, ← Matrix.mulVec_mulVec, h2L, h1L]
  · rw [Units.val_mul, ← Matrix.mulVec_mulVec, h1f j hj, h2f j hj]
  · rw [Units.val_mul, ← Matrix.mulVec_mulVec, h1u, h2u]

theorem Carries.smul {i : Index b n} {u t : Index b n → F} (h : Carries b n F i u t) (c : F) :
    Carries b n F i (c • u) (c • t) := by
  obtain ⟨g, hO, hL, hf, hu⟩ := h
  exact ⟨g, hO, hL, hf, by rw [Matrix.mulVec_smul, hu]⟩

/-- A chord between isotropic lattice vectors with `B(u, t) / κ` a unit, both vanishing at the
partners of the first `i` coordinates. -/
theorem carries_of_chord {i : Index b n} {u t : Index b n → F}
    (hu : u ∈ modelLattice b n F) (ht : t ∈ modelLattice b n F) (huu : form b n F u u = 0)
    (htt : form b n F t t = 0)
    (hut : valuation F ((pinScale b F : F)⁻¹ * form b n F u t) = 1)
    (hfu : ∀ j : Index b n, j < i → u j.rev = 0) (hft : ∀ j : Index b n, j < i → t j.rev = 0) :
    Carries b n F i u t := by
  have he : form b n F u u = form b n F t t := huu.trans htt.symm
  have hB : form b n F u t ≠ 0 := by
    intro h
    rw [h, mul_zero, map_zero] at hut
    exact zero_ne_one hut
  have hp : form b n F u (u - t) ≠ 0 := by
    rw [(form b n F).map_sub_right, huu, zero_sub]
    exact neg_ne_zero.mpr hB
  have hut' : valuation F ((pinScale b F : F)⁻¹ * form b n F t u) = 1 := by
    rw [form_swap, mul_left_comm, map_mul, valuation_formSign, one_mul, hut]
  refine ⟨EpsilonHermitianForm.chordMatrix he hp, ?_, fun x => ?_, fun j hj => ?_, ?_⟩
  · refine (UnitaryGroup.mem_ofForm_iff_epsilonFormOf (id_involutive F) (gram_swap b n F)
      _).mpr fun x y => ?_
    rw [EpsilonHermitianForm.chordMatrix_mulVec, EpsilonHermitianForm.chordMatrix_mulVec]
    exact EpsilonHermitianForm.mem_isometryGroup_iff.mp
      (EpsilonHermitianForm.chord_mem_isometryGroup he hp) x y
  · rw [EpsilonHermitianForm.chordMatrix_mulVec]
    exact EpsilonHermitianForm.chord_mem_iff he hp (sub_mem hu ht)
      (fun x hx => form_ratio_mem hu ht huu htt hut hx)
      (fun x hx => form_ratio_mem ht hu htt huu hut' hx) x
  · rw [EpsilonHermitianForm.chordMatrix_mulVec]
    refine EpsilonHermitianForm.chord_fixed he hp ?_
    rw [form_single_left, Pi.sub_apply, hfu j hj, hft j hj, sub_zero, mul_zero]
  · rw [EpsilonHermitianForm.chordMatrix_mulVec, EpsilonHermitianForm.chord_source]

variable (b n F) in
/-- The basis vector `scale a • e_a` of the lattice. -/
def basisVec (a : Index b n) : Index b n → F := Pi.single a (scale b n F a : F)

omit [ValuativeRel F] in
theorem basisVec_apply_ne {a x : Index b n} (h : x ≠ a) : basisVec b n F a x = 0 :=
  Pi.single_eq_of_ne h _

omit [ValuativeRel F] in
theorem basisVec_apply_self (a : Index b n) : basisVec b n F a a = scale b n F a :=
  Pi.single_eq_same _ _

theorem basisVec_mem (a : Index b n) : basisVec b n F a ∈ modelLattice b n F := by
  refine mem_modelLattice_iff.mpr fun x => ?_
  by_cases h : x = a
  · subst h
    rw [basisVec_apply_self, inv_mul_cancel₀ (Units.ne_zero _)]
    exact Subring.one_mem _
  · rw [basisVec_apply_ne h, mul_zero]
    exact Subring.zero_mem _

omit [ValuativeRel F] in
theorem form_basisVec_right (x : Index b n → F) (a : Index b n) :
    form b n F x (basisVec b n F a) = x a.rev * (gramSign b n F a.rev : F) * scale b n F a :=
  form_single_right x a _

omit [ValuativeRel F] in
theorem form_basisVec_self {a : Index b n} (ha : a ≠ a.rev) :
    form b n F (basisVec b n F a) (basisVec b n F a) = 0 := by
  rw [form_basisVec_right, basisVec_apply_ne (Ne.symm ha), zero_mul, zero_mul]

omit [ValuativeRel F] in
theorem basisVec_of_lt {a : Index b n} (h : (a : ℕ) < n) : basisVec b n F a = Pi.single a 1 := by
  rw [basisVec, scale_of_le h.le, Units.val_one]

theorem valuation_pair (a : Index b n) (ha : a ≠ a.rev) :
    valuation F ((pinScale b F : F)⁻¹ *
      ((scale b n F a : F) * (gramSign b n F a : F) * scale b n F a.rev)) = 1 := by
  have h : (scale b n F a : F) * (gramSign b n F a : F) * scale b n F a.rev =
      (gramSign b n F a : F) * pinScale b F := by
    rw [← scale_mul_rev a ha]
    ring
  rw [h, mul_left_comm, inv_mul_cancel₀ (Units.ne_zero _), mul_one, valuation_gramSign]

/-- The chord from `scale a • e_a` to `scale a' • e_{a'}`, `a' = rev a`. -/
theorem carries_basisVec_rev {i : Index b n} {a : Index b n}
    (ha : a ≠ a.rev) (hadm : ∀ j : Index b n, j < i → a ≠ j.rev ∧ a.rev ≠ j.rev) :
    Carries b n F i (basisVec b n F a) (basisVec b n F a.rev) := by
  have ha' : a.rev ≠ a.rev.rev := by rw [Fin.rev_rev]; exact Ne.symm ha
  refine carries_of_chord (basisVec_mem a) (basisVec_mem a.rev) (form_basisVec_self ha)
    (form_basisVec_self ha') ?_ (fun j hj => basisVec_apply_ne (hadm j hj).1.symm)
    (fun j hj => basisVec_apply_ne (hadm j hj).2.symm)
  rw [form_basisVec_right, Fin.rev_rev, basisVec_apply_self]
  exact valuation_pair a ha

/-- Reduction of an isotropic vector, vanishing at the first `i` coordinates and their
partners, to a multiple of `e_i`. -/
theorem exists_carries {i : Index b n} (hi : (i : ℕ) < n) {z : Index b n → F} (hz0 : z ≠ 0)
    (hzz : form b n F z z = 0) (hz : ∀ j : Index b n, j < i → z j = 0 ∧ z j.rev = 0) :
    ∃ μ : F, Carries b n F i z (μ • Pi.single i 1) := by
  classical
  obtain ⟨a₀, ha₀, hza₀⟩ := exists_ne_rev hz0 hzz
  obtain ⟨f, hfS, hfmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun a : Index b n => a ≠ a.rev ∧ z a ≠ 0)
    (fun a => valuation F ((scale b n F a : F)⁻¹ * z a)) ⟨a₀, by simp [ha₀, hza₀]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfS hfmax
  obtain ⟨hf, hzf⟩ := hfS
  set μ : F := (scale b n F f : F)⁻¹ * z f with hμdef
  have hμ : μ ≠ 0 := mul_ne_zero (inv_ne_zero (Units.ne_zero _)) hzf
  set v : Index b n → F := μ⁻¹ • z with hvdef
  have hvf : v f = scale b n F f := by
    rw [hvdef, Pi.smul_apply, smul_eq_mul, hμdef, mul_inv, inv_inv, mul_assoc,
      inv_mul_cancel₀ hzf, mul_one]
  have hvv : form b n F v v = 0 := by
    rw [hvdef, (form b n F).map_smul_left, (form b n F).map_smul_right, hzz, zero_mul, mul_zero]
  have hvL : v ∈ modelLattice b n F := by
    refine mem_modelLattice_of_isotropic hvv fun a ha => ?_
    by_cases hza : z a = 0
    · rw [hvdef, Pi.smul_apply, hza, smul_zero, mul_zero]
      exact Subring.zero_mem _
    · have hle := hfmax a ⟨ha, hza⟩
      have heq : (scale b n F a : F)⁻¹ * v a = ((scale b n F a : F)⁻¹ * z a) * μ⁻¹ := by
        rw [hvdef, Pi.smul_apply, smul_eq_mul]
        ring
      have hpos : 0 < valuation F μ := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hμ)
      rw [heq, Valuation.mem_integer_iff, map_mul, map_inv₀, mul_inv_le_iff₀ hpos, one_mul]
      exact hle
  have hadm_f : ∀ j : Index b n, j < i → f ≠ j.rev ∧ f.rev ≠ j.rev := fun j hj =>
    ⟨fun h => hzf (by rw [h]; exact (hz j hj).2),
      fun h => hzf (by rw [Fin.rev_injective h]; exact (hz j hj).1)⟩
  have hadm_i : ∀ j : Index b n, j < i → i ≠ j.rev ∧ i.rev ≠ j.rev := by
    intro j hj
    have hj' : (j : ℕ) < i := hj
    have hN := two_mul_le_size b n
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := congrArg Fin.val h
      rw [Fin.val_rev] at this
      omega
    · have := Fin.rev_injective h
      rw [this] at hj'
      exact lt_irrefl _ hj'
  have hi_ne : i ≠ i.rev := ne_rev_of_lt hi
  have hir : i.rev ≠ i.rev.rev := by rw [Fin.rev_rev]; exact Ne.symm hi_ne
  have hf' : f.rev ≠ f.rev.rev := by rw [Fin.rev_rev]; exact Ne.symm hf
  have h1 : Carries b n F i v (basisVec b n F f.rev) := by
    refine carries_of_chord hvL (basisVec_mem _) hvv (form_basisVec_self hf') ?_
      (fun j hj => by rw [hvdef, Pi.smul_apply, (hz j hj).2, smul_zero])
      (fun j hj => basisVec_apply_ne (hadm_f j hj).2.symm)
    rw [form_basisVec_right, Fin.rev_rev, hvf]
    exact valuation_pair f hf
  suffices h : Carries b n F i v (basisVec b n F i) by
    refine ⟨μ, ?_⟩
    have h' := h.smul μ
    rwa [hvdef, smul_inv_smul₀ hμ, basisVec_of_lt hi] at h'
  rcases eq_or_ne f i.rev with hfi | hfi
  · rw [hfi, Fin.rev_rev] at h1
    exact h1
  rcases eq_or_ne f i with hfi' | hfi'
  · rw [hfi'] at h1
    have h2 := carries_basisVec_rev (F := F) (i := i) (a := i.rev) hir
      (fun j hj => ⟨(hadm_i j hj).2, by rw [Fin.rev_rev]; exact (hadm_i j hj).1⟩)
    rw [Fin.rev_rev] at h2
    exact h1.trans h2
  set y : Index b n → F := basisVec b n F f + basisVec b n F i.rev with hydef
  have hyL : y ∈ modelLattice b n F := add_mem (basisVec_mem f) (basisVec_mem i.rev)
  have hy_frev : y f.rev = 0 := by
    rw [hydef, Pi.add_apply, basisVec_apply_ne (Ne.symm hf),
      basisVec_apply_ne (fun h => hfi' (Fin.rev_injective h)), add_zero]
  have hy_i : y i = 0 := by
    rw [hydef, Pi.add_apply, basisVec_apply_ne (Ne.symm hfi'), basisVec_apply_ne hi_ne, add_zero]
  have hy_irev : y i.rev = scale b n F i.rev := by
    rw [hydef, Pi.add_apply, basisVec_apply_ne (Ne.symm hfi), basisVec_apply_self, zero_add]
  have hyy : form b n F y y = 0 := by
    have hs : form b n F y y = form b n F y (basisVec b n F f) +
        form b n F y (basisVec b n F i.rev) := by
      rw [← (form b n F).map_add_right]
    rw [hs, form_basisVec_right, form_basisVec_right, hy_frev, Fin.rev_rev, hy_i, zero_mul,
      zero_mul, zero_mul, zero_mul, add_zero]
  have hy_adm : ∀ j : Index b n, j < i → y j.rev = 0 := fun j hj => by
    rw [hydef, Pi.add_apply, basisVec_apply_ne (hadm_f j hj).1.symm,
      basisVec_apply_ne (hadm_i j hj).2.symm, add_zero]
  have h2 : Carries b n F i (basisVec b n F f.rev) y := by
    refine carries_of_chord (basisVec_mem _) hyL (form_basisVec_self hf') hyy ?_
      (fun j hj => basisVec_apply_ne (hadm_f j hj).2.symm) hy_adm
    have hv := valuation_pair (F := F) f.rev hf'
    rw [Fin.rev_rev] at hv
    rw [hydef, (form b n F).map_add_right, form_basisVec_right, form_basisVec_right, Fin.rev_rev,
      basisVec_apply_self, basisVec_apply_ne (fun h => hfi (by rw [h, Fin.rev_rev])), zero_mul,
      zero_mul, add_zero]
    exact hv
  have h3 : Carries b n F i y (basisVec b n F i) := by
    refine carries_of_chord hyL (basisVec_mem i) hyy (form_basisVec_self hi_ne) ?_ hy_adm
      (fun j hj => basisVec_apply_ne (hadm_i j hj).1.symm)
    have hv := valuation_pair (F := F) i.rev hir
    rw [Fin.rev_rev] at hv
    rw [form_basisVec_right, hy_irev]
    exact hv
  exact (h1.trans h2).trans h3

end Lattice

/-! ### The determinant -/

section Det

variable {b : Family} {n : ℕ} {F : Type u} [Field F]

theorem det_eq_one_or_of_mem_ofForm {g : GeneralLinear (size b n) F}
    (hg : g ∈ UnitaryGroup.ofForm (AlgHom.id F F) (gram b n F)) :
    (g : Mat b n F).det = 1 ∨ (g : Mat b n F).det = -1 := by
  have h : (g : Mat b n F)ᵀ * gram b n F * (g : Mat b n F).map (AlgHom.id F F) = gram b n F := hg
  have hm : (g : Mat b n F).map (AlgHom.id F F) = g := by
    ext
    rfl
  rw [hm] at h
  have hJ : (gram b n F).det ≠ 0 := by
    rw [← coe_gramUnit]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit _)).ne_zero
  have h2 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h2
  have h3 : (g : Mat b n F).det * (g : Mat b n F).det = 1 := by
    apply mul_right_cancel₀ hJ
    linear_combination h2
  exact mul_self_eq_one_iff.mp h3

theorem mem_detCut_oddSO (g : GeneralLinear (size .oddSO n) F) :
    g ∈ detCut .oddSO n F ↔ (g : Mat .oddSO n F).det = 1 := by
  unfold detCut
  rw [ite_eq_left rfl, MonoidHom.mem_ker, Units.ext_iff, Matrix.GeneralLinearGroup.val_det_apply,
    Units.val_one]

variable (n F) in
/-- The diagonal matrix with `-1` at the middle coordinate of `SO_{2n+1}` and `1` elsewhere. -/
def midSign : GeneralLinear (size .oddSO n) F :=
  monomial (Equiv.refl _) fun a => if a = oddMid n then -1 else 1

theorem midSign_mulVec (x : Index .oddSO n → F) :
    (midSign n F : Mat .oddSO n F) *ᵥ x = fun a => (if a = oddMid n then -1 else 1) * x a := by
  funext a
  change ∑ y, (midSign n F : Mat .oddSO n F) a y * x y = _
  rw [Finset.sum_eq_single a (fun y _ hy => by
      rw [midSign, monomial_apply, Equiv.refl_apply, ite_eq_right (Ne.symm hy), zero_mul])
    (fun h => absurd (Finset.mem_univ a) h), midSign, monomial_apply, Equiv.refl_apply,
    ite_eq_left rfl]
  split_ifs <;> simp

theorem midSign_mulVec_of {x : Index .oddSO n → F} (hx : x (oddMid n) = 0) :
    (midSign n F : Mat .oddSO n F) *ᵥ x = x := by
  rw [midSign_mulVec]
  funext a
  by_cases ha : a = oddMid n
  · rw [ha, hx, mul_zero]
  · rw [ite_eq_right ha, one_mul]

theorem det_midSign : (midSign n F : Mat .oddSO n F).det = -1 := by
  rw [midSign, det_monomial]
  simp [apply_ite (Units.val), Finset.prod_ite_eq']

theorem midSign_mem_ofForm :
    midSign n F ∈ UnitaryGroup.ofForm (AlgHom.id F F) (gram .oddSO n F) := by
  refine (UnitaryGroup.mem_ofForm_iff_epsilonFormOf (id_involutive F) (gram_swap .oddSO n F)
    _).mpr fun x y => ?_
  change form .oddSO n F _ _ = form .oddSO n F x y
  rw [form_eq_sum, form_eq_sum]
  simp only [midSign_mulVec]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a = oddMid n
  · rw [ha, rev_oddMid, ite_eq_left rfl]
    ring
  · have ha' : a.rev ≠ oddMid n := fun h => ha (by
      rw [← rev_oddMid] at h
      exact Fin.rev_injective h)
    rw [ite_eq_right ha, ite_eq_right ha', one_mul, one_mul]

theorem midSign_mulVec_mem_iff [ValuativeRel F] [NeZero (2 : F)] (x : Index .oddSO n → F) :
    (midSign n F : Mat .oddSO n F) *ᵥ x ∈ modelLattice .oddSO n F ↔
      x ∈ modelLattice .oddSO n F := by
  rw [mem_modelLattice_iff, mem_modelLattice_iff]
  simp only [midSign_mulVec]
  refine forall_congr' fun a => ?_
  by_cases ha : a = oddMid n
  · rw [ite_eq_left ha, neg_one_mul, mul_neg, neg_mem_iff]
  · rw [ite_eq_right ha, one_mul]

/-- An isometry produced by `Carries` corrected to determinant one. -/
theorem exists_mem_points [ValuativeRel F] [NeZero (2 : F)] {i : Index b n} (hi : (i : ℕ) < n)
    {z : Index b n → F} {μ : F} (h : Carries b n F i z (μ • Pi.single i 1)) :
    ∃ g ∈ points b n F,
      (∀ x, (g : Mat b n F) *ᵥ x ∈ modelLattice b n F ↔ x ∈ modelLattice b n F) ∧
      (∀ j : Index b n, j < i → (g : Mat b n F) *ᵥ Pi.single j 1 = Pi.single j 1) ∧
      (g : Mat b n F) *ᵥ z = μ • Pi.single i 1 := by
  obtain ⟨g, hO, hL, hf, hz⟩ := h
  by_cases hd : g ∈ detCut b n F
  · exact ⟨g, Subgroup.mem_inf.mpr ⟨hO, hd⟩, hL, hf, hz⟩
  cases b with
  | sp =>
    exact absurd (by unfold detCut; rw [ite_eq_right (by decide)]; trivial) hd
  | oddSO =>
    have hdet : (g : Mat .oddSO n F).det = -1 :=
      (det_eq_one_or_of_mem_ofForm hO).resolve_left fun h1 => hd ((mem_detCut_oddSO g).mpr h1)
    have hmid : ∀ j : Index .oddSO n, (j : ℕ) < n → oddMid n ≠ j := fun j hj h => by
      rw [← h, val_oddMid] at hj
      exact lt_irrefl _ hj
    refine ⟨midSign n F * g, Subgroup.mem_inf.mpr ⟨Subgroup.mul_mem _ midSign_mem_ofForm hO, ?_⟩,
      fun x => ?_, fun j hj => ?_, ?_⟩
    · refine (mem_detCut_oddSO _).mpr ?_
      rw [Units.val_mul, Matrix.det_mul, det_midSign, hdet]
      ring
    · rw [Units.val_mul, ← Matrix.mulVec_mulVec, midSign_mulVec_mem_iff, hL]
    · rw [Units.val_mul, ← Matrix.mulVec_mulVec, hf j hj,
        midSign_mulVec_of (Pi.single_eq_of_ne (hmid j (lt_trans hj hi)) _)]
    · rw [Units.val_mul, ← Matrix.mulVec_mulVec, hz, midSign_mulVec_of]
      rw [Pi.smul_apply, Pi.single_eq_of_ne (hmid i hi), smul_zero]

end Det

/-! ### The reduction and the factorization -/

variable (b : Family) (n : ℕ) (K : Type u) [Field K] in
/-- The coordinates of `Sp_{2n}` or `SO_{2n+1}` with its `n` outer hyperbolic pairs. -/
def coordinates : IsotropicFlagCoordinates (points b n K) K (size b n) n
    (UnitaryGroup.ringInvo (AlgHom.id K K) (id_involutive K)) (formSign b) where
  ρ := (points b n K).subtype
  B := form b n K
  size := two_mul_le_size b n
  axis i _ x := by
    rw [form_single_left, one_mul]
    constructor
    · intro h
      exact (mul_eq_zero.mp h).resolve_left (Units.ne_zero _)
    · intro h
      rw [h, mul_zero]
  invariant g x y := (UnitaryGroup.mem_ofForm_iff_epsilonFormOf (id_involutive K)
    (gram_swap b n K) (g : GeneralLinear (size b n) K)).mp (Subgroup.mem_inf.mp g.prop).1 x y

section Padic

open scoped Langlands.PadicField.CanonicalLocalField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] padic_charZero

theorem reducesLines (b : Family) (n : ℕ) :
    (coordinates b n F.Carrier).ReducesLines (integralModel F b n) := by
  intro i hi z hz0 hzz hz
  obtain ⟨μ, hμ⟩ := exists_carries hi hz0 hzz hz
  obtain ⟨g, hgP, hgL, hgf, hgz⟩ := exists_mem_points hi hμ
  refine ⟨⟨⟨g, hgP⟩, (mem_integralModel_iff F b n _).mpr hgL⟩, ?_, fun j hj => ?_⟩
  · rw [mem_initialFlag_iff]
    intro a j hj hja
    change (g : Mat b n F.Carrier) a j = 0
    have := congrFun (hgf j hj) a
    rw [Matrix.mulVec_single_one] at this
    exact this.trans (Pi.single_eq_of_ne (ne_of_gt hja) _)
  · change ((g : Mat b n F.Carrier) *ᵥ z) j = 0
    rw [hgz, Pi.smul_apply, Pi.single_eq_of_ne (ne_of_gt hj), smul_zero]

theorem mem_standardParabolic_of_entries {b : Family} {n : ℕ} (c : EvenOrthogonal.Cuts n)
    (g : points b n F.Carrier)
    (h : ∀ i j : Index b n, j < i → (j : ℕ) < n ∨ (i.rev : ℕ) < n →
      ((g : GeneralLinear (size b n) F.Carrier) : Mat b n F.Carrier) i j = 0) :
    g ∈ (standardParabolic F c).P := by
  change (g : GeneralLinear (size b n) F.Carrier) ∈ (shape (cutLabel b c)).parabolic F.Carrier
  rw [SelfDualBlocks.mem_parabolic_iff F.Carrier (cutLabel_monotone c)]
  intro x y hxy
  have hyx : y < x := lt_of_not_ge fun hle => absurd (cutLabel_monotone c hle) (not_le.mpr hxy)
  refine h x y hyx ?_
  rcases lt_or_ge (cutLabel b c y) 0 with hy | hy
  · exact Or.inl (lt_of_cutLabel_neg hy)
  · exact Or.inr ((rev_lt_last_of_cutLabel_pos (lt_of_le_of_lt hy hxy)).trans_le (last_le c))

open scoped Langlands.Endoscopy.SplitBC.PadicPoints

/-- The scaled lattice stabilizer `integralModel F b n` is a compact model for every standard
parabolic of split `Sp_{2n}` and `SO_{2n+1}`. -/
theorem iwasawaStatement : IwasawaStatement.{u} := fun F b n c =>
  { compact := isCompact_integralModel F b n
    isOpen := isOpen_integralModel F b n
    long_mem := long_mem_integralModel F b n c
    iwasawa := (reducesLines F b n).factor_of_entries
      fun g hg => mem_standardParabolic_of_entries F c g hg }

end Padic

end Langlands.Endoscopy.SplitBC
