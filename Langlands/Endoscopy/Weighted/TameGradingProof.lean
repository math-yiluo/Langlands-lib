import Langlands.Endoscopy.Weighted.TameStage

/-! # Existence of the tame grading -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable Henniart.Laumon IsLocalRing

universe u v

/-- Rational values with infinity, viewed as real values with infinity. -/
def ratToRealTop (a : WithTop ℚ) : WithTop ℝ :=
  WithTop.map (fun t : ℚ => (t : ℝ)) a

theorem ratToRealTop_coe (q : ℚ) : ratToRealTop q = ((q : ℝ) : WithTop ℝ) := rfl

theorem ratToRealTop_top : ratToRealTop ⊤ = ⊤ := rfl

theorem ratToRealTop_zero : ratToRealTop 0 = 0 := by
  change ratToRealTop ((0 : ℚ) : WithTop ℚ) = ((0 : ℝ) : WithTop ℝ)
  rw [ratToRealTop_coe, Rat.cast_zero]

theorem ratToRealTop_injective : Function.Injective ratToRealTop :=
  WithTop.map_injective (Rat.cast_injective (α := ℝ))

theorem ratToRealTop_le_iff {a b : WithTop ℚ} : ratToRealTop a ≤ ratToRealTop b ↔ a ≤ b := by
  induction a with
  | top =>
    induction b with
    | top => simp [ratToRealTop_top]
    | coe b => simp [ratToRealTop_top, ratToRealTop_coe]
  | coe a =>
    induction b with
    | top => simp [ratToRealTop_top, ratToRealTop_coe]
    | coe b => simp [ratToRealTop_coe]

theorem ratToRealTop_lt_iff {a b : WithTop ℚ} : ratToRealTop a < ratToRealTop b ↔ a < b := by
  rw [lt_iff_not_ge, lt_iff_not_ge, ratToRealTop_le_iff]

theorem ratToRealTop_add (a b : WithTop ℚ) :
    ratToRealTop (a + b) = ratToRealTop a + ratToRealTop b := by
  induction a with
  | top => simp [ratToRealTop_top]
  | coe a =>
    induction b with
    | top => simp [ratToRealTop_top, ratToRealTop_coe]
    | coe b =>
      rw [← WithTop.coe_add, ratToRealTop_coe, ratToRealTop_coe, ratToRealTop_coe, Rat.cast_add,
        WithTop.coe_add]

theorem ratToRealTop_min (a b : WithTop ℚ) :
    ratToRealTop (min a b) = min (ratToRealTop a) (ratToRealTop b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (ratToRealTop_le_iff.mpr h)]
  · rw [min_eq_right h, min_eq_right (ratToRealTop_le_iff.mpr h)]

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} (B : TameFrame A)

local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

open Classical in
/-- The normalized value of an element of the tame field, as a rational number
(or `⊤` at zero). -/
def TameFrame.ratValue (x : B.tameField) : WithTop ℚ :=
  if h : (x : Ω) = 0 then ⊤ else ((B.exists_rat_addValuation x.2 h).choose : WithTop ℚ)

theorem TameFrame.ratToRealTop_ratValue (x : B.tameField) :
    ratToRealTop (B.ratValue x) = ν x := by
  unfold TameFrame.ratValue
  split_ifs with h
  · rw [h, AddValuation.map_zero, ratToRealTop_top]
  · exact (B.exists_rat_addValuation x.2 h).choose_spec.1.symm

/-- Finite rational values have denominators prime to the residue characteristic. -/
theorem TameFrame.ratValue_tame (x : B.tameField) (r : ℚ) (h : B.ratValue x = r) :
    ¬ ringChar k ∣ r.den := by
  unfold TameFrame.ratValue at h
  split_ifs at h with h0
  · exact absurd h WithTop.top_ne_coe
  · rw [← WithTop.coe_eq_coe.mp h]
    exact (B.exists_rat_addValuation x.2 h0).choose_spec.2

/-- The normalized valuation of the tame field with rational values. -/
def TameFrame.tameValuation : AddValuation B.tameField (WithTop ℚ) :=
  AddValuation.of B.ratValue
    (by
      unfold TameFrame.ratValue
      simp)
    (ratToRealTop_injective (by
      rw [B.ratToRealTop_ratValue, ratToRealTop_zero]
      exact AddValuation.map_one _))
    (fun x y => by
      rw [← ratToRealTop_le_iff, ratToRealTop_min, B.ratToRealTop_ratValue,
        B.ratToRealTop_ratValue, B.ratToRealTop_ratValue]
      exact AddValuation.map_add _ _ _)
    (fun x y => ratToRealTop_injective (by
      rw [ratToRealTop_add, B.ratToRealTop_ratValue, B.ratToRealTop_ratValue,
        B.ratToRealTop_ratValue]
      exact AddValuation.map_mul _ _ _))

theorem TameFrame.tameValuation_apply (x : B.tameField) : B.tameValuation x = B.ratValue x :=
  rfl

/-- Elements of value at least `r`. -/
def TameFrame.tamePiece (r : ℚ) : AddSubgroup B.tameField where
  carrier := {x | (r : WithTop ℚ) ≤ B.tameValuation x}
  zero_mem' := by
    show (r : WithTop ℚ) ≤ B.tameValuation 0
    rw [AddValuation.map_zero]
    exact le_top
  add_mem' := fun {x y} hx hy =>
    show (r : WithTop ℚ) ≤ B.tameValuation (x + y) from
      le_trans (le_min hx hy) (AddValuation.map_add _ x y)
  neg_mem' := fun {x} hx => by
    show (r : WithTop ℚ) ≤ B.tameValuation (-x)
    rw [AddValuation.map_neg]
    exact hx

theorem TameFrame.mem_tamePiece (r : ℚ) (x : B.tameField) :
    x ∈ B.tamePiece r ↔ (r : WithTop ℚ) ≤ B.tameValuation x :=
  Iff.rfl

theorem TameFrame.mem_tamePiece_iff (r : ℚ) (x : B.tameField) :
    x ∈ B.tamePiece r ↔ ((r : ℝ) : WithTop ℝ) ≤ ν x := by
  rw [B.mem_tamePiece, B.tameValuation_apply, ← ratToRealTop_le_iff, ratToRealTop_coe,
    B.ratToRealTop_ratValue]

theorem TameFrame.addValuation_power (r : ℚ) (hr : ¬ ringChar k ∣ r.den) :
    ν (B.power r hr) = ((r : ℝ) : WithTop ℝ) := by
  unfold TameFrame.power
  rw [addValuation_zpow (B.addValuation_root (tameDen r hr)) r.num, WithTop.coe_eq_coe,
    Rat.cast_def, div_eq_mul_inv]
  rfl

theorem TameFrame.power_ne_zero (r : ℚ) (hr : ¬ ringChar k ∣ r.den) : B.power r hr ≠ 0 :=
  zpow_ne_zero _ (B.root_ne_zero _)

theorem TameFrame.div_power_mem {r : ℚ} (hr : ¬ ringChar k ∣ r.den) {x : B.tameField}
    (hx : x ∈ B.tamePiece r) : (x : Ω) / B.power r hr ∈ sepClosureIntegers F := by
  rw [mem_sepClosureIntegers_iff_addValuation,
    nonneg_addValuation_div_iff (B.addValuation_power r hr)]
  exact (B.mem_tamePiece_iff r x).mp hx

/-- Integral elements of the tame field have residues coming from the maximal
unramified extension. -/
theorem TameFrame.exists_residue_lift {y : Ω} (hy : y ∈ B.tameField)
    (hint : y ∈ sepClosureIntegers F) :
    ∃ c : ResidueField (fixedFieldIntegers F),
      fixedFieldResidueInclusion F c = IsLocalRing.residue (sepClosureIntegers F) ⟨y, hint⟩ := by
  have h0 : 0 ≤ ν y := (mem_sepClosureIntegers_iff_addValuation y).mp hint
  by_cases hpos : 0 < ν y
  · refine ⟨0, ?_⟩
    rw [map_zero, eq_comm, residue_eq_zero_iff_addValuation]
    exact hpos
  · have hv : ν y = 0 := le_antisymm (not_lt.mp hpos) h0
    obtain ⟨c, hcU, hc0, hlt⟩ := B.exists_unramified_of_addValuation_eq_zero hy hv
    have hcint : (⟨c, hcU⟩ : inertiaFixedField F) ∈ fixedFieldIntegers F :=
      (mem_fixedFieldIntegers_iff_addValuation _).mpr hc0.ge
    refine ⟨IsLocalRing.residue (fixedFieldIntegers F) ⟨⟨c, hcU⟩, hcint⟩, ?_⟩
    rw [fixedFieldResidueInclusion_residue, eq_comm, ← sub_eq_zero, ← map_sub,
      residue_eq_zero_iff_addValuation]
    exact hlt

/-- The residue coordinate of `x / π^r` for `x` of value at least `r`. -/
def TameFrame.leadingResidue {r : ℚ} (hr : ¬ ringChar k ∣ r.den) (x : B.tamePiece r) :
    ResidueField (fixedFieldIntegers F) :=
  (B.exists_residue_lift (div_mem x.1.2 (B.power_mem r hr)) (B.div_power_mem hr x.2)).choose

theorem TameFrame.leadingResidue_spec {r : ℚ} (hr : ¬ ringChar k ∣ r.den) (x : B.tamePiece r) :
    fixedFieldResidueInclusion F (B.leadingResidue hr x) =
      IsLocalRing.residue (sepClosureIntegers F)
        ⟨(x.1 : Ω) / B.power r hr, B.div_power_mem hr x.2⟩ :=
  (B.exists_residue_lift (div_mem x.1.2 (B.power_mem r hr)) (B.div_power_mem hr x.2)).choose_spec

theorem TameFrame.leadingResidue_add {r : ℚ} (hr : ¬ ringChar k ∣ r.den)
    (x y : B.tamePiece r) :
    B.leadingResidue hr (x + y) = B.leadingResidue hr x + B.leadingResidue hr y := by
  apply (fixedFieldResidueInclusion F).injective
  rw [map_add, B.leadingResidue_spec, B.leadingResidue_spec, B.leadingResidue_spec, ← map_add]
  exact congrArg _ (Subtype.ext (add_div _ _ _))

/-- The graded reduction in a degree with denominator prime to the residue
characteristic. -/
def TameFrame.tameReduce {r : ℚ} (hr : ¬ ringChar k ∣ r.den) :
    B.tamePiece r →+ AlgebraicClosure k :=
  AddMonoidHom.mk' (fun x => B.residue (B.leadingResidue hr x))
    (fun x y => by rw [B.leadingResidue_add, map_add])

theorem TameFrame.tameReduce_apply {r : ℚ} (hr : ¬ ringChar k ∣ r.den) (x : B.tamePiece r) :
    B.tameReduce hr x = B.residue (B.leadingResidue hr x) :=
  rfl

theorem TameFrame.tameReduce_eq_zero_iff {r : ℚ} (hr : ¬ ringChar k ∣ r.den)
    (x : B.tamePiece r) : B.tameReduce hr x = 0 ↔ (r : WithTop ℚ) < B.tameValuation x := by
  rw [B.tameReduce_apply, map_eq_zero_iff _ B.residue.injective,
    ← map_eq_zero_iff _ (fixedFieldResidueInclusion F).injective, B.leadingResidue_spec,
    residue_eq_zero_iff_addValuation, pos_addValuation_div_iff (B.addValuation_power r hr),
    ← B.ratToRealTop_ratValue, ← ratToRealTop_coe r, ratToRealTop_lt_iff]
  rfl

/-- The graded reduction in every degree; it vanishes in degrees whose
denominator is divisible by the residue characteristic. -/
def TameFrame.reduceAt (r : ℚ) : B.tamePiece r →+ AlgebraicClosure k :=
  if hr : ringChar k ∣ r.den then 0 else B.tameReduce hr

theorem TameFrame.reduceAt_of_dvd {r : ℚ} (hr : ringChar k ∣ r.den) : B.reduceAt r = 0 :=
  dite_eq_left hr

theorem TameFrame.reduceAt_of_not_dvd {r : ℚ} (hr : ¬ ringChar k ∣ r.den) :
    B.reduceAt r = B.tameReduce hr :=
  dite_eq_right hr

/-- The graded field structure on the tame field. -/
def TameFrame.tameGradedField : GradedField B.tameField (AlgebraicClosure k) where
  val := B.tameValuation
  piece := B.tamePiece
  mem_piece := B.mem_tamePiece
  reduce := B.reduceAt
  ker_reduce r x := by
    by_cases hr : ringChar k ∣ r.den
    · rw [B.reduceAt_of_dvd hr, AddMonoidHom.zero_apply]
      refine iff_of_true rfl (lt_of_le_of_ne ((B.mem_tamePiece r x.1).mp x.2) fun h => ?_)
      exact B.ratValue_tame x.1 r h.symm hr
    · rw [B.reduceAt_of_not_dvd hr]
      exact B.tameReduce_eq_zero_iff hr x
  tame r x h := by
    rw [← Algebra.ringChar_eq k (AlgebraicClosure k)]
    exact B.ratValue_tame x r h

open Classical in
/-- Teichmüller representatives of the residues. -/
def TameFrame.teich (z : AlgebraicClosure k) : fixedFieldIntegers F :=
  if hz : z = 0 then 0 else (B.exists_teichmuller z hz).choose

theorem TameFrame.residue_teich (z : AlgebraicClosure k) :
    B.residue (IsLocalRing.residue (fixedFieldIntegers F) (B.teich z)) = z := by
  unfold TameFrame.teich
  split_ifs with hz
  · rw [map_zero, map_zero, hz]
  · exact (B.exists_teichmuller z hz).choose_spec.1

theorem TameFrame.teich_order (z : AlgebraicClosure k) (hz : z ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ B.teich z ^ (Nat.card k ^ m - 1) = 1 := by
  unfold TameFrame.teich
  rw [dite_eq_right hz]
  exact (B.exists_teichmuller z hz).choose_spec.2

theorem TameFrame.exists_lift (r : ℚ) (hr : ¬ ringChar k ∣ r.den) (z : AlgebraicClosure k) :
    ∃ x : B.tamePiece r,
      x.val.val = B.power r hr * fixedFieldToSepClosure F (B.teich z).val ∧
        B.reduceAt r x = z := by
  have hU : fixedFieldToSepClosure F (B.teich z).val ∈ B.tameField :=
    (le_sup_left : inertiaFixedField F ≤ B.tameField) (B.teich z).val.2
  let y : B.tameField := ⟨_, mul_mem (B.power_mem r hr) hU⟩
  have hteich : 0 ≤ ν (fixedFieldToSepClosure F (B.teich z).val) :=
    (mem_fixedFieldIntegers_iff_addValuation _).mp (B.teich z).2
  have hy : y ∈ B.tamePiece r := by
    rw [B.mem_tamePiece_iff]
    show _ ≤ ν (B.power r hr * fixedFieldToSepClosure F (B.teich z).val)
    rw [AddValuation.map_mul, B.addValuation_power r hr]
    exact le_add_of_nonneg_right hteich
  refine ⟨⟨y, hy⟩, rfl, ?_⟩
  rw [B.reduceAt_of_not_dvd hr, B.tameReduce_apply]
  have hres : B.leadingResidue hr ⟨y, hy⟩ =
      IsLocalRing.residue (fixedFieldIntegers F) (B.teich z) := by
    apply (fixedFieldResidueInclusion F).injective
    rw [B.leadingResidue_spec, fixedFieldResidueInclusion_residue]
    exact congrArg _ (Subtype.ext (mul_div_cancel_left₀ _ (B.power_ne_zero r hr)))
  rw [hres, B.residue_teich]

theorem TameFrame.reduce_eq (r : ℚ) (hr : ¬ ringChar k ∣ r.den) (x : B.tamePiece r) :
    ∃ hx : x.val.val / B.power r hr ∈ sepClosureIntegers F,
      IsLocalRing.residue (sepClosureIntegers F) ⟨x.val.val / B.power r hr, hx⟩ =
        fixedFieldResidueInclusion F (B.residue.symm (B.reduceAt r x)) :=
  ⟨B.div_power_mem hr x.2, by
    rw [B.reduceAt_of_not_dvd hr, B.tameReduce_apply, RingEquiv.symm_apply_apply,
      B.leadingResidue_spec]⟩

/-- The tame grading attached to a tame frame. -/
def TameFrame.tameGrading : TameGrading B where
  graded := B.tameGradedField
  val_eq x := by
    rw [← B.ratToRealTop_ratValue]
    rfl
  reduce_eq := B.reduce_eq
  teich := B.teich
  residue_teich := B.residue_teich
  teich_zero := dite_eq_left rfl
  teich_order := B.teich_order
  lift_mem r hr z := B.exists_lift r hr z

/-- Every tame frame carries a tame grading. -/
theorem tameGrading : TameGradingStatement.{u, v} := by
  intro k _ _ F _ _ _ _ A B
  exact ⟨B.tameGrading⟩

end Langlands.Endoscopy.Weighted
