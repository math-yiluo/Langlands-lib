import Langlands.Global.HermitianColumnGram

/-! # Finite changes of columns for the skew-Hermitian plane -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory Module Langlands.Shimura Set Filter
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel
section Ring
variable {D : Type} [Ring D]

/-- Right multiplication of a column. -/
def columnRight (x : D × D) (a : D) : D × D := (x.1 * a,x.2 * a)

/-- Right linear combination of two columns. -/
def combineColumns (x y a : D × D) : D × D := columnRight x a.1 + columnRight y a.2

variable {R : Type} [CommRing R] [Algebra R D] (τ : AlgebraInvolution R D)

theorem skewColumnPair_add_left (x y z : D × D) :
    skewColumnPair τ (x + y) z = skewColumnPair τ x z + skewColumnPair τ y z := by
  simp [skewColumnPair,add_mul]
  abel

theorem skewColumnPair_add_right (x y z : D × D) :
    skewColumnPair τ x (y + z) = skewColumnPair τ x y + skewColumnPair τ x z := by
  simp [skewColumnPair,mul_add]
  abel

theorem skewColumnPair_columnRight_left (x y : D × D) (a : D) :
    skewColumnPair τ (columnRight x a) y = τ a * skewColumnPair τ x y := by
  simp [skewColumnPair,columnRight,τ.apply_mul,mul_assoc,mul_sub]

theorem skewColumnPair_columnRight_right (x y : D × D) (a : D) :
    skewColumnPair τ x (columnRight y a) = skewColumnPair τ x y * a := by
  simp [skewColumnPair,columnRight,mul_assoc,sub_mul]

theorem skewColumnPair_combineColumns (x y a b : D × D) :
    skewColumnPair τ (combineColumns x y a) (combineColumns x y b) =
      τ a.1 * (skewColumnPair τ x x * b.1 + skewColumnPair τ x y * b.2) +
      τ a.2 * (skewColumnPair τ y x * b.1 + skewColumnPair τ y y * b.2) := by
  simp only [combineColumns, skewColumnPair_add_left, skewColumnPair_columnRight_left,
    skewColumnPair_add_right, skewColumnPair_columnRight_right, add_mul, mul_add, mul_assoc, add_add_add_comm]

/-- Correction along the first column to make the second isotropic when
`h` is one half and the first row of the Gram matrix is `(0,1)`. -/
def correctColumn (h : R) (x y : D × D) : D × D :=
  y + columnRight x (h • skewColumnPair τ y y)

/-- A pair of columns with the standard skew-Hermitian Gram matrix. -/
def StandardColumns (x y : D × D) : Prop :=
  skewColumnPair τ x x = 0 ∧ skewColumnPair τ x y = 1 ∧ skewColumnPair τ y y = 0

end Ring

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)

theorem standardColumns_correctColumn {x y : B × B} (hx : skewColumnPair σ x x = 0)
    (hy : skewColumnPair σ x y = 1) : StandardColumns σ x (correctColumn σ (2 : ℚ)⁻¹ x y) := by
  have hyx : skewColumnPair σ y x = -1 := by
    rw [← neg_neg (skewColumnPair σ y x), ← skewColumnPair_swap σ x y, hy, σ.apply_one]
  refine ⟨hx,by simp [correctColumn,skewColumnPair_add_right,skewColumnPair_columnRight_right,hx,hy],?_⟩
  have he : (2 : ℚ)⁻¹ • skewColumnPair σ y y + (2 : ℚ)⁻¹ • skewColumnPair σ y y =
      skewColumnPair σ y y := by rw [← smul_add, ← two_smul ℚ, inv_smul_smul₀ two_ne_zero]
  simp only [correctColumn, skewColumnPair_add_left, skewColumnPair_columnRight_left,
    skewColumnPair_add_right, skewColumnPair_columnRight_right, σ.apply_smul,
    skewColumnPair_swap, hx, hy, hyx, mul_zero, add_zero, one_mul, neg_mul, mul_one, smul_neg]
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_sub, he, sub_self]

variable [Module.Finite ℚ B]

theorem IndependentColumns.surjective {x y : B × B} (h : IndependentColumns x y)
    (hdiv : ∀ a : B, a ≠ 0 → IsUnit a) : Function.Surjective (combineColumns x y) := by
  let f : B × B →ₗ[ℚ] B × B := {
    toFun := combineColumns x y
    map_add' := by intros; ext <;> simp [combineColumns,columnRight,mul_add] <;> abel
    map_smul' := by intros; ext <;> simp [combineColumns,columnRight,smul_add] }
  apply LinearMap.surjective_of_injective (f := f)
  apply (injective_iff_map_eq_zero f).mpr
  rintro ⟨a,b⟩ he
  change columnRight x a + columnRight y b = 0 at he
  have hb : b = 0 := by
    by_contra hb
    obtain ⟨u,rfl⟩ := hdiv b hb
    have he' := congrArg (fun z => columnRight z (↑u⁻¹ : B)) (eq_neg_of_add_eq_zero_left he)
    apply h.2 (-(a * (↑u⁻¹ : B)))
    simpa [columnRight, mul_assoc] using congrArg Neg.neg he'
  subst b
  have ha : a = 0 := by
    by_contra ha
    obtain ⟨u,rfl⟩ := hdiv a ha
    apply h.1
    change x = (0,0)
    simpa [columnRight, mul_assoc] using congrArg (fun z => columnRight z (↑u⁻¹ : B)) he
  simp [ha]

private theorem mixed_ne_zero (hdiv : ∀ a : B, a ≠ 0 → IsUnit a) {x y : B × B}
    (hi : IndependentColumns x y) (hx : skewColumnPair σ x x = 0) : skewColumnPair σ x y ≠ 0 := by
  intro hxy
  have h (z : B × B) : skewColumnPair σ x z = 0 := by
    obtain ⟨a,rfl⟩ := hi.surjective hdiv z
    simp [combineColumns, skewColumnPair_add_right, skewColumnPair_columnRight_right,hx,hxy]
  apply hi.1
  have h₁ := h (0,1)
  have h₂ := h (1,0)
  simp [skewColumnPair] at h₁ h₂
  exact Prod.ext (σ.involutive.injective (h₁.trans σ.apply_zero.symm))
    (σ.involutive.injective (h₂.trans σ.apply_zero.symm))

/-- Coefficients for a change of columns normalizing the first Gram row.
The last condition makes the change diagonal unless the scale is one. -/
def NormalizesColumnRow (x y a b : B × B) (s : ℝ) : Prop :=
  skewColumnPair σ (combineColumns x y a) (combineColumns x y a) = 0 ∧
  skewColumnPair σ (combineColumns x y a) (combineColumns x y b) = 1 ∧
  (s = 1 ∨ (a.2 = 0 ∧ b.1 = 0))

private theorem normalize_full_gram (hdiv : ∀ a : B, a ≠ 0 → IsUnit a) (d : B × B × B) :
    ∃ a b : B × B, ∀ x y : B × B, IndependentColumns x y →
      skewColumnPair σ x x = d.1 → skewColumnPair σ x y = d.2.1 → skewColumnPair σ y y = d.2.2 →
      NormalizesColumnRow σ x y a b 1 := by
  by_cases h : ∃ x y : B × B, IndependentColumns x y ∧ skewColumnPair σ x x = d.1 ∧
      skewColumnPair σ x y = d.2.1 ∧ skewColumnPair σ y y = d.2.2
  · obtain ⟨u,v,hi,hu,huv,hv⟩ := h
    obtain ⟨a,ha⟩ := hi.surjective hdiv (1,0)
    obtain ⟨b,hb⟩ := hi.surjective hdiv (0,1)
    refine ⟨a,b,?_⟩
    intro x y _ hx hxy hy
    have he (c : B × B) : skewColumnPair σ (combineColumns x y a) (combineColumns x y c) =
        skewColumnPair σ (combineColumns u v a) (combineColumns u v c) := by
      have hyx : skewColumnPair σ y x = skewColumnPair σ v u := by
        apply neg_injective
        rw [← skewColumnPair_swap σ x y, ← skewColumnPair_swap σ u v, hxy,huv]
      rw [skewColumnPair_combineColumns, skewColumnPair_combineColumns, hyx, hx, hu, hxy, huv, hy, hv]
    refine ⟨?_,?_,Or.inl rfl⟩
    · rw [he,ha]; simp [skewColumnPair]
    · rw [he,ha,hb]; simp [skewColumnPair,σ.apply_one]
  · exact ⟨0,0,fun x y hi hx hxy hy => (h ⟨x,y,hi,hx,hxy,hy⟩).elim⟩

/-- A finite collection of Gram entries gives a finite collection of normalizing
changes, even when the second self-pairing is unrestricted in the isotropic case. -/
theorem exists_finite_column_changes (hdiv : ∀ a : B, a ≠ 0 → IsUnit a) {S : Set B} (hS : S.Finite) :
    ∃ T : Set (B × B), T.Finite ∧ ∀ (s : ℝ) (x y : B × B), IndependentColumns x y →
      skewColumnPair σ x x ∈ S → skewColumnPair σ x y ∈ S →
      (skewColumnPair σ x x ≠ 0 → s = 1 ∧ skewColumnPair σ y y ∈ S) →
      ∃ a ∈ T, ∃ b ∈ T, NormalizesColumnRow σ x y a b s := by
  choose a b hab using normalize_full_gram σ hdiv
  have hd : ∀ d : B, ∃ e : B, d ≠ 0 → d * e = 1 := by
    intro d
    by_cases h : d = 0
    · exact ⟨0,fun he => (he h).elim⟩
    obtain ⟨u,rfl⟩ := hdiv d h
    exact ⟨↑u⁻¹,fun _ => u.mul_inv⟩
  choose e he using hd
  have hf := hS.prod (hS.prod hS)
  refine ⟨_,((hf.image a).union (hf.image b)).union
    ((hS.image (fun d => ((0 : B),e d))).insert (1,0)),?_⟩
  intro s x y hi hx hxy hy
  by_cases h : skewColumnPair σ x x = 0
  · have hm := he (skewColumnPair σ x y) (mixed_ne_zero σ hdiv hi h)
    have heq' : combineColumns x y (1,0) = x := by ext <;> simp [combineColumns,columnRight]
    refine ⟨(1,0),Or.inr (mem_insert _ _),(0,e (skewColumnPair σ x y)),
      Or.inr (mem_insert_of_mem _ ⟨_,hxy,rfl⟩),?_,?_,Or.inr ⟨rfl,rfl⟩⟩
    · rwa [heq']
    · have heq : combineColumns x y (0,e (skewColumnPair σ x y)) =
          columnRight y (e (skewColumnPair σ x y)) := by ext <;> simp [combineColumns,columnRight]
      rw [heq,heq',skewColumnPair_columnRight_right,hm]
  obtain ⟨rfl,hy'⟩ := hy h
  let d := (skewColumnPair σ x x,skewColumnPair σ x y,skewColumnPair σ y y)
  have hd' : d ∈ S ×ˢ S ×ˢ S := ⟨hx,hxy,hy'⟩
  exact ⟨a d,Or.inl (Or.inl ⟨d,hd',rfl⟩),b d,Or.inl (Or.inr ⟨d,hd',rfl⟩),
    hab d x y hi rfl rfl rfl⟩

end Langlands.Global.WeilSiegel
