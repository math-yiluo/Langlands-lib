import Langlands.Endoscopy.Weighted.FacetCorootBounds
import Langlands.GroupScheme.Dynamic.UnipotentAdjointNilpotent

/-! # Recognizing the full fixer by coroot displacements -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart.CorootTest

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GroupScheme.Lie.FieldLie GeometricLie RationalLie
open FixesRational

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option synthInstance.maxHeartbeats 160000

attribute [local instance] rootsFinite affineBaseChange

variable {D : BasedDatum.{i,x,y}} {R I : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {N : ℕ} {W : Words I} {v : ToralPoint D ℚ}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
local notation "V" => Additive (lieKernel C.G (SeparableClosure F))

variable {w : D.X →ₗ[ℤ] ℤ}

variable (C) in
/-- Positive support relative to the given apartment cocharacter. -/
def Positive (w : D.X →ₗ[ℤ] ℤ) (X : V) : Prop :=
  ∀ a : Option R, part C a X ≠ 0 → 0 < w (wt a)

theorem Positive.toral {X : V} (h : Positive C w X) : part C none X = 0 := by
  by_contra hn
  simpa [wt] using h none hn

theorem weight_induction (w : D.X →ₗ[ℤ] ℤ) {q : Option R → Prop}
    (step : ∀ m, (∀ b, w (wt b) < w (wt m) → q b) → q m) (m : Option R) : q m := by
  let r : Option R → Option R → Prop := fun a b => w (wt a) < w (wt b)
  have : IsTrans (Option R) r := ⟨fun _ _ _ hab hbc => lt_trans hab hbc⟩
  have : Std.Irrefl r := ⟨fun a => lt_irrefl (w (wt a))⟩
  exact (Finite.wellFounded_of_trans_of_irrefl r).induction m step

variable (C) in
/-- The difference between the transformed toral vector and the original one. -/
def diff (T : Module.End K V) (H : ToralPoint D K) : V :=
  T (C.expand (H, 0)) - C.expand (H, 0)

variable (C) in
theorem add_diff (T : Module.End K V) (H : ToralPoint D K) :
    C.expand (H, 0) + diff C T H = T (C.expand (H, 0)) := by
  unfold diff
  abel

theorem commutation_eq {T : Module.End K V} (hT : ∀ X Y : V, T ⁅X, Y⁆ = ⁅T X, T Y⁆)
    (J H : ToralPoint D K) (m : Option R) :
    J (wt m) • part C m (diff C T H) = H (wt m) • part C m (diff C T J) -
      part C m ⁅diff C T J, diff C T H⁆ := by
  have h := hT (C.expand (J, 0)) (C.expand (H, 0))
  rw [lie_toral_toral, map_zero, ← add_diff C T J, ← add_diff C T H, add_lie, lie_add,
    lie_toral_toral, zero_add, lie_add, ← lie_skew (diff C T J) (C.expand (H, 0))] at h
  have h' := congrArg (part C m) h
  rw [map_zero, map_add, map_add, map_neg, part_lie_toral, part_lie_toral] at h'
  rw [eq_neg_of_add_eq_zero_left h'.symm]
  abel

/-- The diagonal coroot test controls all columns on the Cartan subalgebra. -/
theorem bound_diff {T : Module.End K V} (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy W) (hT : ∀ X Y : V, T ⁅X, Y⁆ = ⁅T X, T Y⁆)
    (hpos : ∀ H, Positive C w (diff C T H))
    (htest : ∀ a : R, C.splitBound v 0 (part C (some a) (diff C T (toralCoroot K a))))
    {d : ℚ} {H : ToralPoint D K} (hH : C.splitBound v d (C.expand (H, 0))) :
    C.splitBound v d (diff C T H) := by
  apply bound_of_parts C
  intro m
  revert d H
  induction m using weight_induction w with
  | step m ih =>
    intro d H hH
    cases m with
    | none =>
      rw [(hpos H).toral]
      exact FixesRational.splitBound_zero _ _ _
    | some a =>
      let J := toralCoroot K a
      have he := commutation_eq (C := C) hT J H (some a)
      have hu : J (wt (some a)) = 2 := by
        rw [wt, show J = toralCoroot K a from rfl, toralCoroot_apply,
          RootPairing.root_coroot_two, Int.cast_ofNat]
      rw [hu] at he
      apply bound_cancel (val_two P hp hr a)
      rw [he]
      apply bound_sub
      · refine FixesRational.splitBound_smul C v _ ?_ (htest a)
        rw [sub_zero]
        rw [splitBound, LinearEquiv.symm_apply_apply] at hH
        exact hH.1 _
      · rw [← zero_add d]
        refine bound_lie_component hp hr hC _ (hpos J).toral ?_
        intro i j hij hi hj
        have hi' := hpos J (some i) hi
        have hj' := hpos H j hj
        rw [wt] at hi'
        constructor
        · exact ih (some i) (by rw [hij, map_add, wt]; exact lt_add_of_pos_right _ hj')
            (coroot_integral v C a)
        · exact ih j (by rw [hij, map_add]; exact lt_add_of_pos_left _ hi') hH

/-- The commuting equation for a root vector, after projecting to one component. -/
theorem root_eq {T : Module.End K V} (hT : ∀ X Y : V, T ⁅X, Y⁆ = ⁅T X, T Y⁆)
    (H : ToralPoint D K) (a : R) (m : Option R) :
    (H (wt m) - H (D.datum.root a)) • part C m (T (C.root a)) =
      -part C m ⁅diff C T H, T (C.root a)⁆ := by
  have h := hT (C.expand (H, 0)) (C.root a)
  rw [lie_toral_root, map_smul, ← add_diff C T H, add_lie] at h
  have h' := congrArg (part C m) h
  rw [map_add, map_smul, part_lie_toral] at h'
  rw [sub_smul, h']
  abel

/-- An integral action on toral inputs and the identity on the diagonal
force integrality on every root vector. -/
theorem bound_root {T : Module.End K V} (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy W) (hT : ∀ X Y : V, T ⁅X, Y⁆ = ⁅T X, T Y⁆)
    (hpos : ∀ H, Positive C w (diff C T H))
    (hdiag : ∀ a : R, part C (some a) (T (C.root a)) = C.root a)
    (htest : ∀ a : R, C.splitBound v 0 (part C (some a) (diff C T (toralCoroot K a))))
    (a : R) : C.splitBound v (v (D.datum.root a)) (T (C.root a)) := by
  apply bound_of_parts C
  intro m
  induction m using weight_induction w with
  | step m ih =>
    by_cases hm : m = some a
    · rw [hm, hdiag, splitBound_root_iff]
    obtain ⟨b, hb⟩ := separate P hp hr hm
    apply bound_cancel hb
    rw [wt, root_eq hT]
    apply bound_neg
    have hJ := bound_diff hp hr hC hT hpos htest (coroot_integral v C b)
    rw [← zero_add (v (D.datum.root a))]
    refine bound_lie_component hp hr hC _ (hpos _).toral ?_
    intro i j hij hi _
    have hi' := hpos (toralCoroot K b) (some i) hi
    rw [wt] at hi'
    exact ⟨bound_part C hJ _, ih j (by rw [hij, map_add]; exact lt_add_of_pos_left _ hi')⟩

/-- Invertibility on the lattice follows from preservation and unipotence. -/
theorem bound_of_nilpotent {T : Module.End K V} (v : ToralPoint D ℚ) (hn : IsNilpotent (T - 1))
    {d : ℚ} (h : ∀ X, C.splitBound v d X → C.splitBound v d (T X)) (X : V)
    (hx : C.splitBound v d (T X)) : C.splitBound v d X := by
  obtain ⟨n, hn⟩ := hn
  have aux (j : ℕ) (Y : V) (hy : C.splitBound v d (T Y)) (hz : ((T - 1) ^ j) Y = 0) :
      C.splitBound v d Y := by
    induction j generalizing Y with
    | zero =>
      rw [pow_zero, Module.End.one_apply] at hz
      rw [hz]
      exact FixesRational.splitBound_zero C _ _
    | succ j ih =>
      rw [pow_succ, Module.End.mul_apply] at hz
      have h' : C.splitBound v d (T ((T - 1) Y)) := by
        rw [LinearMap.sub_apply, Module.End.one_apply, map_sub]
        exact bound_sub (h _ hy) hy
      have ht := bound_sub hy (ih _ h' hz)
      rwa [LinearMap.sub_apply, Module.End.one_apply, sub_sub_cancel] at ht
  exact aux n X hx (by rw [hn]; rfl)

theorem criterion {T : Module.End K V} (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hC : C.NormalizedBy W) (hT : ∀ X Y : V, T ⁅X, Y⁆ = ⁅T X, T Y⁆)
    (hpos : ∀ H, Positive C w (diff C T H))
    (hdiag : ∀ a : R, part C (some a) (T (C.root a)) = C.root a)
    (hn : IsNilpotent (T - 1)) :
    (∀ d X, C.splitBound v d (T X) ↔ C.splitBound v d X) ↔
      ∀ a : R, C.splitBound v 0 (part C (some a) (diff C T (toralCoroot K a))) := by
  constructor
  · intro h a
    have ha := coroot_integral v C a
    exact bound_part C (bound_sub ((h _ _).mpr ha) ha) _
  intro ht d
  have pres (X : V) (hx : C.splitBound v d X) : C.splitBound v d (T X) := by
    rw [← sum_part C X, map_sum]
    apply FixesRational.splitBound_sum C v
    rintro (_ | a) _
    · have h := bound_part C hx none
      rw [part_none] at h ⊢
      rw [← add_diff]
      exact FixesRational.splitBound_add C v h (bound_diff hp hr hC hT hpos ht h)
    · rw [part_some, map_smul]
      exact FixesRational.splitBound_smul C v _ (hx.2 a) (bound_root hp hr hC hT hpos hdiag ht a)
  exact fun X => ⟨bound_of_nilpotent v hn pres X, pres X⟩

end Langlands.Endoscopy.Weighted.Facet.Chart.CorootTest
