import Langlands.Endoscopy.Weighted.FacetMoveSection
import Langlands.Endoscopy.Weighted.FacetNonTameReduction

/-! # Support of an apartment move at a fixed depth -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Move

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Wild FixerTopology
open Langlands.GroupScheme LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie RationalLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {S : SplitChart R k}
  {v w : ToralPoint D ℚ} {d : ℚ} {t : Transport R k} {e N : ℕ}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "kbar" => AlgebraicClosure k
local notation "ι" => Fin (Module.finrank ℤ D.X) ⊕ R

attribute [local instance] Chart.rootsFinite

private theorem strict_toral (H : ToralPoint D K) (c : ℝ)
    (h : ∀ j, (c : WithTop ℝ) < ν (H (Module.finBasis ℤ D.X j))) (χ : D.X) :
    (c : WithTop ℝ) < ν (H χ) := by
  let U : AddSubgroup D.X := {
    carrier := {a | (c : WithTop ℝ) < ν (H a)}
    zero_mem' := by simp
    add_mem' := by
      intro a b ha hb
      simp only [Set.mem_ofPred_eq, map_add]
      exact lt_of_lt_of_le (lt_min ha hb) ((ν).map_add _ _)
    neg_mem' := by
      intro a ha
      simpa [Set.mem_ofPred_eq, map_neg, AddValuation.map_neg] using ha }
  have hs : Submodule.span ℤ (Set.range (Module.finBasis ℤ D.X)) ≤ U.toIntSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact h j
  rw [Module.Basis.span_eq] at hs
  exact hs (Submodule.mem_top (R := ℤ) (x := χ))

theorem exact_iff {X : Additive (lieKernel C.G K)} (hX : C.splitBound v d X) (a : Option R) :
    ExactAt C v d X a ↔ ∃ i : ι, block i = a ∧
      ν (coords C X i) = (((d - coordShift v a : ℚ) : ℝ) : WithTop ℝ) := by
  constructor
  · cases a with
    | some a => exact fun h => ⟨.inr a, rfl, h⟩
    | none =>
      rintro ⟨χ, hχ⟩
      by_contra h
      have hs (j) : ((d : ℝ) : WithTop ℝ) < ν ((C.expand.symm X).1 (Module.finBasis ℤ D.X j)) := by
        apply lt_of_le_of_ne (hX.1 _)
        intro he
        exact h ⟨.inl j, rfl, by rw [coordShift, sub_zero]; exact he.symm⟩
      exact (strict_toral _ _ hs χ).ne hχ.symm
  · rintro ⟨(j | a), rfl, he⟩
    · rw [show block (.inl j : ι) = none from rfl, coordShift, sub_zero] at he
      exact ⟨Module.finBasis ℤ D.X j, he⟩
    · exact he

/-- Each exact output coordinate receives a contribution from an exact input
coordinate through an entry attaining the matrix bound. -/
theorem source {q : GeometricLie.Points K C.G} (hf : Sends C q v w)
    {X : Additive (lieKernel C.G K)} (hX : C.splitBound v d X) {b : Option R}
    (hb : ExactAt C w d (adjoint C.G K q X) b) :
    ∃ a, ExactAt C v d X a ∧ Tight C q v w a b := by
  obtain ⟨j, rfl, hj⟩ := (exact_iff (hf _ _ hX) b).mp hb
  by_contra h
  apply (lt_irrefl (ν (coords C (adjoint C.G K q X) j)))
  conv_lhs => rw [hj]
  conv_rhs => rw [← sum_axis C X, map_sum, map_sum, Finset.sum_apply]
  apply (ν).map_lt_sum WithTop.coe_ne_top
  intro i _
  rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, AddValuation.map_mul]
  have he : (((d - coordShift w (block j) : ℚ) : ℝ) : WithTop ℝ) =
      (((d - coordShift v (block i) : ℚ) : ℝ) : WithTop ℝ) +
      (((coordShift v (block i) - coordShift w (block j) : ℚ) : ℝ) : WithTop ℝ) := by
    rw [← WithTop.coe_add, ← Rat.cast_add, sub_add_sub_cancel]
  rw [he]
  have hi := (bound_iff C _ _ _).mp hX i
  have hij := (sends_iff C q v w).mp hf i j
  rcases hi.eq_or_lt with hi | hi
  · rcases hij.eq_or_lt with hij | hij
    · exact False.elim (h ⟨block i, (exact_iff hX _).mpr ⟨i, rfl, hi.symm⟩,
        .inr ⟨i, j, rfl, rfl, hij.symm⟩⟩)
    · exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top hi.le hij
  · exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top hi hij

private theorem axis_exact (C : Chart R P) (v : ToralPoint D ℚ) (a : R) (b : Option R) :
    ExactAt C v (coordShift v (some a)) (axis C (.inr a)) b ↔ b = some a := by
  change ExactAt C v (coordShift v (block (.inr a))) (axis C (.inr a)) b ↔ _
  rw [exact_iff (bound_axis C v (.inr a))]
  constructor
  · rintro ⟨i, rfl, hi⟩
    by_cases he : i = Sum.inr a
    · subst i; rfl
    simp only [coords_axis, he, ↓reduceIte, AddValuation.map_zero] at hi
    exact (WithTop.top_ne_coe hi).elim
  · rintro rfl
    exact ⟨.inr a, rfl, by simp [coords_axis, block]⟩

/-- Each root block is paired with a block where the valuation bound is
attained in both directions. -/
theorem contact {q : GeometricLie.Points K C.G} (hf : Sends C q v w)
    (hr : Sends C q⁻¹ w v) (a : R) :
    ∃ b, Tight C q v w (some a) b ∧ Tight C q⁻¹ w v b (some a) := by
  have hx := bound_axis C v (.inr a)
  have he := (axis_exact C v a (some a)).mpr rfl
  have hi : adjoint C.G K q⁻¹ (adjoint C.G K q (axis C (.inr a))) = axis C (.inr a) := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  obtain ⟨b, hb, hrb⟩ := source hr (hf _ _ hx) (b := some a) (by rw [hi]; exact he)
  obtain ⟨c, hc, hcb⟩ := source hf hx hb
  obtain rfl := (axis_exact C v a c).mp hc
  exact ⟨b, hcb, hrb⟩

open private integral_iff reduces_zero reduces_one reduces_at_zero from
  Langlands.Endoscopy.Weighted.FacetNonTameReduction

attribute [local instance] affineBaseChange

private theorem reduces_move {q : GeometricLie.Points K C.G}
    {h j : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (M : C.OriginModel S) {s : M.model.integralSections}
    (hs : M.model.integralPointMap s = sectionsEquiv C.G (C.point j * q * (C.point h)⁻¹))
    {c : K} {X : Additive (lieKernel C.G K)} {Z : Residues R k} (hz : Reduced C h c X Z) :
    Reduced C j c (adjoint C.G K q X) (action S (M.special (M.model.reduction s)) Z) := by
  let u := M.special (M.model.reduction s)
  let r := M.model.integralPointMap s
  have hi : r ∈ M.model.integralPoints := ⟨s, rfl⟩
  let Y := c⁻¹ • adjoint C.G K (C.point h) X
  have hY : C.splitBound 0 0 Y := (integral_iff C _).mpr ⟨Z, hz⟩
  have hb := (((M.mem_integralPoints r).mp hi).2 Y).mpr hY
  obtain ⟨W, hW⟩ := (integral_iff C _).mp hb
  have he : W = action S u Z := by
    rw [action_apply, LinearEquiv.eq_symm_apply]
    exact M.adjoint s Y Z W hz hW
  rw [← he]
  unfold Y r at hW
  rw [hs, MulEquiv.symm_apply_apply, map_smul, ← Module.End.mul_apply, ← map_mul,
    inv_mul_cancel_right,
    map_mul, Module.End.mul_apply] at hW
  exact hW

private theorem root_reduces (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) (a : R) :
    Reduced C h (Lie.characterValue (C.L.weight (D.datum.root a)) h : K)
      (axis C (.inr a)) (line k a) := by
  have he : axis C (.inr a) = C.expand (0, Pi.single a 1) :=
    C.expand.symm_apply_eq.mp (Denominator.expand_symm_root C a)
  unfold Reduced
  rw [he, C.adjoint_point_expand, map_smul, LinearEquiv.symm_apply_apply]
  constructor
  · intro χ
    simp only [Prod.smul_fst, smul_zero, line, LinearMap.zero_apply]
    exact reduces_zero
  · intro i
    by_cases hi : i = a
    · subst i
      simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, line, Pi.single_eq_same,
        mul_one, inv_mul_cancel₀ (Lie.characterValue (C.L.weight (D.datum.root a)) h).ne_zero]
      exact reduces_one
    · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, line, Pi.single_eq_of_ne hi, mul_zero]
      exact reduces_zero

/-- The Cartan goes to blocks with tame target shifts. Each tight edge out
of a root gives an active block of its image under the same residue action. -/
theorem exists_action (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (M : C.OriginModel S) {q : GeometricLie.Points K C.G}
    (hq : ∀ σ ∈ B.tameField.fixingSubgroup, σ • q = q)
    (hf : Sends C q v w) (hb : Sends C q⁻¹ w v)
    (hg : Grid C e q) (he : ¬ ringChar k ∣ e) :
    ∃ g : GeometricLie.Points kbar S.G,
      (∀ Z, Coset (ringChar k) w 0 (action S g (Z, 0))) ∧
      ∀ a : R, ∀ b, Tight C q v w (some a) b → Active (action S g (line k a)) b := by
  obtain ⟨h, j, hh, hj, s, hs⟩ := integral hp hr ht M hq hf hb
  refine ⟨M.special (M.model.reduction s), ?_, ?_⟩
  · intro Z b hZ
    obtain ⟨H, hH⟩ := exists_toral_lift (P := P) 0 Z
      (fun hd => (LiftGrade.tame_zero (k := k) hd).elim)
    let X := C.expand (B.geometricPoint H, 0)
    have hx : Reduced C h 1 X (Z, 0) := by
      unfold Reduced X
      rw [inv_one, one_smul, C.adjoint_point_expand, LinearEquiv.symm_apply_apply]
      refine ⟨fun χ => reduces_at_zero (hH χ), fun a => ?_⟩
      simp only [Pi.zero_apply, mul_zero]
      exact reduces_zero
    have hX : C.splitBound v 0 X := by
      apply (hh.splitBound_iff _ _).mp
      apply (integral_iff C _).mpr
      unfold Reduced at hx
      rw [inv_one, one_smul] at hx
      exact ⟨_, hx⟩
    have hout := ((reduces_move M hs hx).active (v := w) hj (d := 0) (by simp) b).mp hZ
    obtain ⟨a, ha, hab⟩ := source hf hX hout
    cases a with
    | none => exact hg.tame he _ _ hab
    | some a =>
      simp only [X, ExactAt, LinearEquiv.symm_apply_apply, Pi.zero_apply, AddValuation.map_zero] at ha
      exact (WithTop.top_ne_coe ha).elim
  · intro a b hab
    apply ((reduces_move M hs (root_reduces (C := C) h a)).active
      (v := w) hj (d := v (D.datum.root a)) (hh a) b).mpr
    apply (exact_iff (hf _ _ (bound_axis C v (.inr a))) b).mpr
    rcases hab with ⟨ha, -⟩ | ⟨i, l, hi, hl, hil⟩
    · cases ha
    have ha : i = Sum.inr a := by cases i <;> simp_all only [block, Sum.elim_inl, Sum.elim_inr,
      reduceCtorEq, Option.some.injEq]
    subst i
    exact ⟨l, hl, hil⟩

end Langlands.Endoscopy.Weighted.Facet.Move
