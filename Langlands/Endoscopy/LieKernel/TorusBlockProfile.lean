import Langlands.MathlibBase

/-! # Block sizes in a nonarchimedean lattice -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.TorusCutoff

open Set Real IsUltrametricDist

variable {E : Type*} [NormedField E] [IsUltrametricDist E] {I : Type} [Fintype I]

/-- Coordinates above a given block vanish. -/
def Below (d : I → ℝ) (i : I) (w : I → E) : Prop := ∀ j, d i < d j → w j = 0

/-- The size of the block in the intersection with the corresponding flag space. -/
def size (d : I → ℝ) (i : I) (S : Set (I → E)) : ℝ :=
  sSup {r | ∃ w ∈ S, Below d i w ∧ ∃ j, d j = d i ∧ r = ‖w j‖}

variable {d : I → ℝ} {i : I} {S : Set (I → E)} {r : ℝ}

omit [IsUltrametricDist E] [Fintype I] in
theorem size_le (h0 : (0 : I → E) ∈ S)
    (h : ∀ w ∈ S, Below d i w → ∀ j, d j = d i → ‖w j‖ ≤ r) : size d i S ≤ r := by
  apply csSup_le
  · exact ⟨_, 0, h0, fun _ _ => rfl, i, rfl, rfl⟩
  · rintro _ ⟨w, hw, hb, j, hj, rfl⟩
    exact h w hw hb j hj

omit [IsUltrametricDist E] in
theorem le_size (h : ∃ C : ℝ, ∀ w ∈ S, ‖w‖ ≤ C) {w : I → E} (hw : w ∈ S)
    (hb : Below d i w) (j : I) (hj : d j = d i) : ‖w j‖ ≤ size d i S := by
  refine le_csSup ?_ ⟨w, hw, hb, j, hj, rfl⟩
  obtain ⟨C, hC⟩ := h
  refine ⟨C, ?_⟩
  rintro _ ⟨v, hv, _, l, _, rfl⟩
  exact (norm_le_pi_norm _ _).trans (hC v hv)

/-- A linear map congruent to the identity modulo the maximal ideal. -/
def Small (k : (I → E) →ₗ[E] (I → E)) : Prop := ∀ w ≠ 0, ‖k w - w‖ < ‖w‖

variable {k : (I → E) →ₗ[E] (I → E)}

theorem Small.norm_eq (hk : Small k) (w : I → E) : ‖k w‖ = ‖w‖ := by
  by_cases h : w = 0
  · simp [h]
  have H := hk w h
  rw [sub_eq_add_neg] at H
  simpa only [norm_neg] using norm_eq_of_add_norm_lt_max
    (H.trans_le (by simp : ‖w‖ ≤ max ‖k w‖ ‖-w‖))

theorem Small.solve (hk : Small k) (P : I → Prop) (w : I → E) :
    ∃ v, ‖v‖ = ‖w‖ ∧ (∀ j, P j → k v j = w j) ∧ (∀ j, ¬P j → v j = w j) := by
  classical
  let L : (I → E) →ₗ[E] (I → E) := LinearMap.pi fun j =>
    if P j then (LinearMap.proj j).comp k else LinearMap.proj j
  have hL : ∀ v j, L v j = if P j then k v j else v j := by
    intro v j
    by_cases hj : P j <;> simp [L, hj]
  have hs : Small L := by
    intro v hv
    apply (pi_norm_lt_iff (norm_pos_iff.mpr hv)).mpr
    intro j
    rw [Pi.sub_apply, hL]
    split
    · exact (norm_le_pi_norm (k v - v) j).trans_lt (hk v hv)
    · simpa using norm_pos_iff.mpr hv
  have hinj : Function.Injective L := by
    intro v u h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    rw [← hs.norm_eq, map_sub, h, sub_self, norm_zero]
  obtain ⟨v, rfl⟩ := LinearMap.surjective_of_injective hinj w
  exact ⟨v, (hs.norm_eq v).symm, fun j hj => by rw [hL, ite_eq_left hj],
    fun j hj => by rw [hL, ite_eq_right hj]⟩

/-- On a vector whose largest coordinate lies in the block, a small change
preserves the norm of at least one coordinate in that block. -/
theorem Small.block (hk : Small k) {v : I → E} (hv : v ≠ 0)
    (hb : Below d i (k v)) (hl : ∀ j, d j < d i → ‖v j‖ < ‖v‖) :
    ∃ j, d j = d i ∧ ‖v j‖ = ‖v‖ ∧ ‖k v j‖ = ‖v‖ := by
  have h : ¬ ‖v‖ < ‖v‖ := lt_irrefl _
  rw [pi_norm_lt_iff (norm_pos_iff.mpr hv)] at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  have he := le_antisymm (norm_le_pi_norm v j) hj
  have hsub := (norm_le_pi_norm (k v - v) j).trans_lt (hk v hv)
  rw [Pi.sub_apply, sub_eq_add_neg] at hsub
  have hjk : ‖k v j‖ = ‖v‖ := by
    rw [← he]
    simpa only [norm_neg] using norm_eq_of_add_norm_lt_max
      (hsub.trans_le (by simp [he] : ‖v‖ ≤ max ‖k v j‖ ‖-v j‖))
  refine ⟨j, le_antisymm (le_of_not_gt fun hj' => ?_)
    (le_of_not_gt fun hj' => (hl j hj').ne he), he, hjk⟩
  rw [hb j hj', norm_zero] at hjk
  exact (norm_pos_iff.mpr hv).ne hjk

/-- If the lattice contains all sufficiently small changes in higher coordinates
and is sufficiently narrow in lower coordinates, its block size is unchanged. -/
theorem size_image (hk : Small k) (h0 : (0 : I → E) ∈ S)
    (hadd : ∀ v ∈ S, ∀ w ∈ S, v + w ∈ S) (hbdd : ∃ C : ℝ, ∀ w ∈ S, ‖w‖ ≤ C)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (has : a < size d i S)
    (hlo : ∀ w ∈ S, ∀ j, d j < d i → ‖w j‖ ≤ a)
    (hmid : ∀ w ∈ S, ∀ j, d j = d i → ‖w j‖ ≤ b)
    (hhi : ∀ w, ‖w‖ ≤ b → (∀ j, d j ≤ d i → w j = 0) → w ∈ S) :
    size d i (k '' S) = size d i S := by
  classical
  have bound (w : I → E) (hw : w ∈ S) (j : I) (hj : d j ≤ d i) : ‖w j‖ ≤ b := by
    rcases hj.eq_or_lt with h | h
    · exact hmid w hw j h
    · exact (hlo w hw j h).trans hab
  have hsub (w v : I → E) (hw : w ∈ S) (hv : ‖v‖ ≤ b) (hw' : ‖w‖ ≤ b)
      (he : ∀ j, d j ≤ d i → v j = w j) : v ∈ S := by
    have h : v - w ∈ S := by
      apply hhi
      · rw [sub_eq_add_neg]
        exact (norm_add_le_max _ _).trans (max_le hv (by rwa [norm_neg]))
      · exact fun j hj => by rw [Pi.sub_apply, he j hj, sub_self]
    simpa using hadd _ h _ hw
  have hkd : ∃ C : ℝ, ∀ w ∈ k '' S, ‖w‖ ≤ C := by
    obtain ⟨C,hC⟩ := hbdd
    refine ⟨C, ?_⟩
    rintro _ ⟨w,hw,rfl⟩
    rw [hk.norm_eq]
    exact hC _ hw
  apply le_antisymm
  · refine size_le (S := k '' S) ⟨0, h0, map_zero k⟩ ?_
    rintro _ ⟨w,hw,rfl⟩ hkw l _
    apply (norm_le_pi_norm _ _).trans
    rw [hk.norm_eq]
    by_cases h : ‖w‖ ≤ a
    · exact h.trans has.le
    obtain ⟨j,hj,he,_⟩ := hk.block (norm_pos_iff.mp (ha.trans_lt (not_le.mp h))) hkw
      (fun j hj => (hlo w hw j hj).trans_lt (not_le.mp h))
    have hwb := he.symm.le.trans (hmid w hw j hj)
    let v := fun l => if d l ≤ d i then w l else 0
    have hv : v ∈ S := by
      refine hsub w v hw ((pi_norm_le_iff_of_nonneg (ha.trans hab)).2 ?_) hwb
        (fun l hl => ite_eq_left hl)
      intro l
      dsimp [v]
      split
      · exact (norm_le_pi_norm w l).trans hwb
      · simpa using ha.trans hab
    have hbelow : Below d i v := fun l hl => ite_eq_right (not_le.mpr hl)
    simpa [v, hj, he] using le_size hbdd hv hbelow j hj
  · suffices size d i S ≤ max a (size d i (k '' S)) from (le_max_iff.mp this).resolve_left
      (not_le.mpr has)
    apply size_le h0
    intro w hw hw' l hl
    apply (norm_le_pi_norm _ _).trans
    rw [le_max_iff]
    by_cases h : ‖w‖ ≤ a
    · exact Or.inl h
    right
    have hwb : ‖w‖ ≤ b := by
      apply (pi_norm_le_iff_of_nonneg (ha.trans hab)).mpr
      intro j
      rcases le_or_gt (d j) (d i) with h|h
      · exact bound w hw j h
      · rw [hw' j h, norm_zero]; exact ha.trans hab
    obtain ⟨v, hnorm, hkv, hv⟩ := hk.solve (fun j => d i < d j) w
    have hvs := hsub w v hw (hnorm.le.trans hwb) hwb (fun j hj => hv j (not_lt.mpr hj))
    have hvb : Below d i (k v) := fun j hj => (hkv j hj).trans (hw' j hj)
    have hvlarge : a < ‖v‖ := hnorm.symm ▸ (not_le.mp h)
    obtain ⟨j,hj,_,he⟩ := hk.block (norm_pos_iff.mp (ha.trans_lt hvlarge)) hvb
      (fun j hj => (hlo v hvs j hj).trans_lt hvlarge)
    rw [← hnorm, ← he]
    exact le_size hkd ⟨v,hvs,rfl⟩ hvb j hj

omit [IsUltrametricDist E]

variable {Γ : Type*} [Group Γ] {T : Subgroup Γ} {h : Γ → ℝ}

/-- A diagonal realization of the subgroup, with both comparisons to the height. -/
structure Frame (T : Subgroup Γ) (h : Γ → ℝ) (I : Type) [Fintype I]
    (E : Type*) [NormedField E] where
  M : Γ →* Module.End E (I → E)
  wt : T → I → ℝ
  diag : ∀ (t : T) w i, ‖M t.val w i‖ = exp (wt t i) * ‖w i‖
  C : ℝ
  Cpos : 0 < C
  bound : ∀ g w, ‖M g w‖ ≤ exp (h g + C) * ‖w‖
  reflect : ∀ (t : T) B, (∀ i, |wt t i| ≤ B) → h t.val ≤ B + C

namespace Frame

variable (A : Frame T h I E)

theorem act_mul (g f : Γ) (w : I → E) : A.M (g * f) w = A.M g (A.M f w) := by
  rw [map_mul]; rfl

@[simp] theorem act_inv (g : Γ) (w : I → E) : A.M g⁻¹ (A.M g w) = w := by
  rw [← A.act_mul, inv_mul_cancel, map_one]; rfl

@[simp] theorem act_cancel (g : Γ) (w : I → E) : A.M g (A.M g⁻¹ w) = w := by
  rw [← A.act_mul, mul_inv_cancel, map_one]; rfl

omit [IsUltrametricDist E] in
theorem wt_mul (t u : T) : A.wt (t*u) = A.wt t + A.wt u := by
  funext i
  apply Real.exp_injective
  have he := A.diag (t*u) (fun _ => 1) i
  simpa only [Subgroup.coe_mul, A.act_mul, A.diag t, A.diag u, norm_one, mul_one,
    Pi.add_apply, Real.exp_add] using he.symm

omit [IsUltrametricDist E] in
@[simp] theorem wt_one : A.wt 1 = 0 := by
  exact left_eq_add.mp (by simpa only [mul_one] using A.wt_mul 1 1)

omit [IsUltrametricDist E] in
@[simp] theorem wt_inv (t : T) : A.wt t⁻¹ = -A.wt t := by
  exact eq_neg_of_add_eq_zero_left (by rw [← A.wt_mul, inv_mul_cancel, A.wt_one])

def lattice (g : Γ) := {w | ‖A.M g⁻¹ w‖ ≤ 1}

theorem zero_mem (g : Γ) : 0 ∈ A.lattice g := by simp [lattice]


theorem add_mem [IsUltrametricDist E] (g : Γ) (v : I → E) (hv : v ∈ A.lattice g) (w : I → E)
    (hw : w ∈ A.lattice g) : v+w ∈ A.lattice g := by
  change ‖A.M g⁻¹ (v+w)‖ ≤ 1
  rw [map_add]
  exact (norm_add_le_max _ _).trans (max_le hv hw)

theorem lattice_mul (g f : Γ) : A.lattice (g * f) = A.M g '' A.lattice f := by
  ext w
  constructor
  · intro hw
    exact ⟨A.M g⁻¹ w, by simpa [lattice, A.act_mul] using hw, A.act_cancel _ _⟩
  · rintro ⟨v,hv,rfl⟩
    simpa [lattice, A.act_mul] using hv

theorem outer (g : Γ) (w : I → E) (hw : w ∈ A.lattice g) : ‖w‖ ≤ exp (h g + A.C) := by
  have h' := (A.bound g (A.M g⁻¹ w)).trans (mul_le_of_le_one_right (exp_pos _).le hw)
  rwa [A.act_cancel] at h'

theorem bdd (g : Γ) : ∃ D : ℝ, ∀ w ∈ A.lattice g, ‖w‖ ≤ D := ⟨_, A.outer g⟩

theorem inner (g : Γ) (w : I → E) (hw : ‖w‖ ≤ exp (-(h g⁻¹ + A.C))) : w ∈ A.lattice g := by
  refine (A.bound _ _).trans ((mul_le_mul_of_nonneg_left hw (exp_pos _).le).trans ?_)
  rw [← exp_add, add_neg_cancel, exp_zero]

theorem size_lower (g : Γ) (d : I → ℝ) (i : I) :
    exp (-(h g⁻¹ + A.C)) ≤ size d i (A.lattice g) := by
  classical
  let v : I → E := Pi.single i 1
  let w := A.M g⁻¹ v
  have hv : ‖v‖ = 1 := by rw [show v = Pi.single i (1 : E) from rfl, Pi.norm_single, norm_one]
  have hw : w ≠ 0 := by
    intro hzero
    have : v = 0 := by rw [← A.act_cancel g v, show A.M g⁻¹ v = 0 from hzero, map_zero]
    simp [this] at hv
  have hI : Nonempty I := ⟨i⟩
  obtain ⟨j,hj⟩ := Finite.exists_max (fun j => ‖w j‖)
  have he := le_antisymm (norm_le_pi_norm w j) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hj)
  have hp := norm_pos_iff.mpr hw
  have hm : (w j)⁻¹ • v ∈ A.lattice g := by
    change ‖A.M g⁻¹ _‖ ≤ 1
    rw [map_smul, norm_smul, norm_inv, he, show A.M g⁻¹ v = w from rfl, inv_mul_cancel₀ hp.ne']
  have hl : Below d i ((w j)⁻¹ • v) := by
    intro l hl
    have hne : l ≠ i := by rintro rfl; exact lt_irrefl _ hl
    simp [v, hne]
  refine le_trans ?_ (le_size (A.bdd _) hm hl i rfl)
  rw [Pi.smul_apply, norm_smul, norm_inv, he, exp_neg, show v i = 1 by simp [v], norm_one, mul_one]
  apply inv_anti₀ hp
  simpa [hv] using A.bound g⁻¹ v

def profile (d : I → ℝ) (g : Γ) (i : I) := log (size d i (A.lattice g))

@[simp] theorem exp_profile (d : I → ℝ) (g : Γ) (i : I) :
    exp (A.profile d g i) = size d i (A.lattice g) :=
  exp_log ((exp_pos _).trans_le (A.size_lower g d i))

theorem profile_bounds (d : I → ℝ) (g : Γ) (i : I) :
    -(h g⁻¹ + A.C) ≤ A.profile d g i ∧ A.profile d g i ≤ h g + A.C := by
  rw [← exp_le_exp, ← exp_le_exp (x := A.profile d g i), A.exp_profile]
  exact ⟨A.size_lower g d i, size_le (A.zero_mem _) fun w hw _ j _ =>
    (norm_le_pi_norm w j).trans (A.outer _ _ hw)⟩

/-- The order parameter separates different logarithmic weights. -/
def Separates (d : I → ℝ) : Prop := ∀ i j, d i = d j → ∀ t, A.wt t i = A.wt t j

theorem profile_mul (hd : A.Separates d) (t : T) (g : Γ) :
    A.profile d (t.val * g) = A.wt t + A.profile d g := by
  funext i
  suffices H : ∀ (u : T) (f : Γ), A.profile d (u.val * f) i ≤ A.wt u i + A.profile d f i by
    have h' := H t⁻¹ (t.val * g)
    simp only [Subgroup.coe_inv, inv_mul_cancel_left, A.wt_inv, Pi.neg_apply] at h'
    exact le_antisymm (H t g) (by rw [Pi.add_apply]; linarith)
  intro u f
  rw [← exp_le_exp, exp_add, A.exp_profile, A.exp_profile]
  apply size_le (A.zero_mem _)
  intro v hv hb j hj
  rw [A.lattice_mul] at hv
  obtain ⟨w,hw,rfl⟩ := hv
  have hw' : Below d i w := by
    intro l hl
    have he := A.diag u w l
    rw [hb _ hl, norm_zero] at he
    exact norm_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (exp_pos _).ne')
  rw [A.diag, hd j i hj u]
  exact mul_le_mul_of_nonneg_left (le_size (A.bdd _) hw hw' _ hj) (exp_pos _).le

/-- Deep in a chamber, fixed small left translations preserve the profile. -/
theorem profile_small [IsUltrametricDist E] (hd : A.Separates d) (g : Γ) (t : T)
    {B : ℝ} (hB : 0 < B) (hg : h g + A.C ≤ B) (hgi : h g⁻¹ + A.C ≤ B)
    (ht : ∀ i j, d i < d j → A.wt t i + 4*B < A.wt t j)
    (k : Γ) (hk : Small (A.M k)) :
    A.profile d (k * (t.val * g)) = A.profile d (t.val * g) := by
  funext i
  have houter (w : I → E) (hw : w ∈ A.lattice (t.val * g)) (j : I) :
      ‖w j‖ ≤ exp (A.wt t j + B) := by
    rw [A.lattice_mul] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [A.diag, exp_add]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ _).trans
      ((A.outer _ _ hv).trans (exp_le_exp.mpr hg))) (exp_pos _).le
  unfold profile
  rw [A.lattice_mul k]
  apply congrArg log
  refine size_image hk (A.zero_mem _) (A.add_mem _) (A.bdd _) (a := exp (A.wt t i - 2*B))
    (b := exp (A.wt t i + B)) (exp_pos _).le (exp_le_exp.mpr (by linarith)) ?_ ?_ ?_ ?_
  · rw [← A.exp_profile, A.profile_mul hd, Pi.add_apply, exp_lt_exp]
    linarith [(A.profile_bounds d g i).1]
  · intro w hw j hj
    exact (houter w hw j).trans (exp_le_exp.mpr (by linarith [ht j i hj]))
  · intro w hw j hj
    simpa only [hd j i hj t] using houter w hw j
  · intro w hw hz
    rw [A.lattice_mul]
    refine ⟨A.M t.val⁻¹ w, A.inner _ _ ?_, A.act_cancel _ _⟩
    apply (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr
    intro j
    rw [← Subgroup.coe_inv, A.diag, A.wt_inv, Pi.neg_apply]
    rcases le_or_gt (d j) (d i) with hj|hj
    · rw [hz j hj, norm_zero, mul_zero]; exact (exp_pos _).le
    · refine (mul_le_mul_of_nonneg_left ((norm_le_pi_norm w j).trans hw) (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      linarith [ht i j hj]

end Frame
end Langlands.Endoscopy.LieKernel.TorusCutoff
