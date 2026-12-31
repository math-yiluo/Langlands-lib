import Langlands.Endoscopy.Weighted.CurvePowerBounds
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Algebra.Category.Ring.Constructions

/-! # Bounds on regular functions of a sequence of integral points -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Langlands.Endoscopy.Weighted.CurvePowerBounds

variable {L : Type u} [Field L] {X Y Z : Scheme.{u}}

/-- Evaluate a global regular function at a field point. -/
def valueAt (z : Spec (CommRingCat.of L) ⟶ Z) : Γ(Z, ⊤) →+* L :=
  (z.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom).hom

theorem valueAt_comp (z : Spec (CommRingCat.of L) ⟶ Z) (f : Z ⟶ Y) (a : Γ(Y, ⊤)) :
    valueAt (z ≫ f) a = valueAt z (f.appTop a) := rfl

private def boundedValues (V : ValuationSubring L) (z : ℕ → (Spec (CommRingCat.of L) ⟶ Z)) :
    Subring Γ(Z, ⊤) where
  carrier := {a | ∃ d : L, d ≠ 0 ∧ d ∈ V ∧ ∀ n, d * valueAt (z n) a ∈ V}
  zero_mem' := ⟨1, one_ne_zero, V.one_mem, by simp⟩
  one_mem' := ⟨1, one_ne_zero, V.one_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨d, hd, hdV, ha⟩ ⟨e, he, heV, hb⟩
    refine ⟨d * e, mul_ne_zero hd he, mul_mem hdV heV, fun n => ?_⟩
    rw [map_add, mul_add, mul_assoc, mul_left_comm d e]
    exact add_mem (mul_mem heV (ha n)) (by rw [mul_assoc]; exact mul_mem hdV (hb n))
  neg_mem' := by
    rintro a ⟨d, hd, hdV, ha⟩
    refine ⟨d, hd, hdV, fun n => ?_⟩
    rw [map_neg, mul_neg]
    exact neg_mem (ha n)
  mul_mem' := by
    rintro a b ⟨d, hd, hdV, ha⟩ ⟨e, he, heV, hb⟩
    refine ⟨d * e, mul_ne_zero hd he, mul_mem hdV heV, fun n => ?_⟩
    rw [map_mul, mul_mul_mul_comm]
    exact mul_mem (ha n) (hb n)

local notation "D" => Spec (CommRingCat.of L)
local notation "gen" V => Spec.map (CommRingCat.ofHom (algebraMap V L))

private theorem integral_value (V : ValuationSubring L) (g : Spec (CommRingCat.of V) ⟶ Y)
    (a : Γ(Y, ⊤)) : valueAt ((gen V) ≫ g) a ∈ V := by
  rw [valueAt_comp, valueAt, Scheme.ΓSpecIso_naturality]
  exact ((Scheme.ΓSpecIso (.of V)).hom (g.appTop a) : V).property

/-- A function on the generic fibre of an affine model has one denominator on
an entire sequence of points admitting integral lifts. -/
theorem affine_denominator (V : ValuationSubring L) [IsAffine Y]
    {u : Z ⟶ Y} {v : Z ⟶ D} {f : Y ⟶ Spec (CommRingCat.of V)}
    (h : IsPullback u v f (gen V)) (z : ℕ → (D ⟶ Z)) (hv : ∀ n, z n ≫ v = 𝟙 D)
    (hu : ∀ n, ∃ g : Spec (CommRingCat.of V) ⟶ Y, z n ≫ u = (gen V) ≫ g) (a : Γ(Z, ⊤)) :
    ∃ d : L, d ≠ 0 ∧ ∀ n, d * valueAt (z n) a ∈ V := by
  have hgen := CommRingCat.closure_range_union_range_eq_top_of_isPushout
    (isPushout_appTop_of_isPullback h)
  have hb : ⊤ ≤ boundedValues V z := by
    rw [← hgen, Subring.closure_le]
    rintro _ (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · refine ⟨1, one_ne_zero, V.one_mem, fun n => ?_⟩
      obtain ⟨g, hg⟩ := hu n
      rw [one_mul, ← valueAt_comp, hg]
      exact integral_value V g b
    · let c := valueAt (𝟙 D) b
      have hc : ∃ d : L, d ≠ 0 ∧ d ∈ V ∧ d * c ∈ V := by
        by_cases e : c ∈ V
        · exact ⟨1, one_ne_zero, V.one_mem, by rwa [one_mul]⟩
        have hn : c ≠ 0 := fun h0 => e (h0.symm ▸ V.zero_mem)
        exact ⟨c⁻¹, inv_ne_zero hn, (V.mem_or_inv_mem c).resolve_left e, by
          rw [inv_mul_cancel₀ hn]; exact V.one_mem⟩
      obtain ⟨d, hd, hdV, hdc⟩ := hc
      refine ⟨d, hd, hdV, fun n => ?_⟩
      rw [← valueAt_comp, hv n]
      exact hdc
  obtain ⟨d, hd, -, ha⟩ := hb (show a ∈ (⊤ : Subring Γ(Z, ⊤)) from trivial)
  exact ⟨d, hd, ha⟩

/-- A regular function on a closed subscheme of the fibre of a relative affine
scheme is bounded on points whose ambient images extend along one base lift. -/
theorem closed_fibre_denominator (V : ValuationSubring L)
    {f : Y ⟶ X} [IsAffineHom f] {x : D ⟶ X} {u : Z ⟶ Y} {v : Z ⟶ D}
    (h : IsPullback u v f x) (r : Spec (CommRingCat.of V) ⟶ X) (hr : x = (gen V) ≫ r)
    {J : Scheme.{u}} (i : J ⟶ Z) [IsClosedImmersion i] (z : ℕ → (D ⟶ J))
    (hv : ∀ n, z n ≫ i ≫ v = 𝟙 D)
    (hu : ∀ n, ∃ g : Spec (CommRingCat.of V) ⟶ Y, g ≫ f = r ∧ z n ≫ i ≫ u = (gen V) ≫ g)
    (a : Γ(J, ⊤)) : ∃ d : L, d ≠ 0 ∧ ∀ n, d * valueAt (z n) a ∈ V := by
  have : IsAffine Z := by
    have : IsAffineHom v := MorphismProperty.of_isPullback (P := @IsAffineHom) h inferInstance
    exact isAffine_of_isAffineHom v
  obtain ⟨b, rfl⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine i).2 a
  rw [hr] at h
  let hV := IsPullback.of_hasPullback f r
  have hp := IsPullback.of_right' h hV
  have : IsAffine (pullback f r) := isAffine_of_isAffineHom (pullback.snd f r)
  refine affine_denominator V hp (fun n => z n ≫ i) (fun n => by rw [Category.assoc, hv]) ?_ b
  intro n
  obtain ⟨g, hg, hgn⟩ := hu n
  refine ⟨pullback.lift g (𝟙 _) (by rw [hg, Category.id_comp]), ?_⟩
  apply hV.hom_ext
  · simp only [Category.assoc, IsPullback.lift_fst, pullback.lift_fst, hgn]
  · simp only [Category.assoc, IsPullback.lift_snd, pullback.lift_snd, Category.comp_id]
    rw [← Category.assoc i, ← Category.assoc, hv, Category.id_comp]


/-- The same sequence may be embedded differently for each valuation ring. -/
theorem BoundedPowers.of_closed_fibre {k : Type u} [Field k] [Algebra k L]
    {f : Y ⟶ X} [IsAffineHom f] {x : D ⟶ X} {u : Z ⟶ Y} {v : Z ⟶ D}
    (h : IsPullback u v f x) {J : Scheme.{u}} (z : ℕ → (D ⟶ J))
    (a : Γ(J, ⊤)) {c : L} (ha : ∀ n, valueAt (z n) a = c ^ n)
    (hi : ∀ V : ValuationSubring L, (∀ b : k, algebraMap k L b ∈ V) →
      ∃ (r : Spec (CommRingCat.of V) ⟶ X) (i : J ⟶ Z), x = (gen V) ≫ r ∧
        IsClosedImmersion i ∧ (∀ n, z n ≫ i ≫ v = 𝟙 D) ∧
          ∀ n, ∃ g : Spec (CommRingCat.of V) ⟶ Y, g ≫ f = r ∧ z n ≫ i ≫ u = (gen V) ≫ g) :
    BoundedPowers k c := by
  intro V hV
  obtain ⟨r, i, hr, hi', hv, hu⟩ := hi V hV
  simpa only [ha] using closed_fibre_denominator V h r hr i z hv hu a

end Langlands.Endoscopy.Weighted.CurvePowerBounds
