import Langlands.Endoscopy.Weighted.FacetIwahoriHecke
import Langlands.Endoscopy.Weighted.FacetStandardGeometricGradingProof
import Langlands.Endoscopy.Weighted.FacetChartDirection

/-! # Opposite root coordinates in the depth-zero grade -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000

variable {D : BasedDatum.{i,x,y}} {R I : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {z : ToralPoint D ℚ}

local notation "κ" => AlgebraicClosure k

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {W : Words I} {N : ℕ}

private theorem invert_eq (τ : TameOperator k) (d : ℚ) (x : κ) (m n : ℤ) (r s : κ)
    (hm : (m : κ) ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0) (h : (m : κ) = r * s * n)
    (ht : ringChar k ∣ d.den → x = 0) :
    ((n : κ) * (s * τ.onGrade d x))⁻¹ = r * τ.onGrade (-d) ((m : κ) * x)⁻¹ := by
  by_cases hd : ringChar k ∣ d.den
  · simp [ht hd]
  have he := TransportGeneration.multiplier_add τ (r := -d) (s := d) (by simpa using hd) hd
  rw [neg_add_cancel, TameOperator.multiplier_zero'] at he
  have hn : (n : κ) ≠ 0 := by
    intro h0
    apply hm
    rw [h,h0,mul_zero]
  have h1 : τ.multiplier d ≠ 0 := fun h0 => by simp [h0] at he
  have h2 : τ.multiplier (-d) = (τ.multiplier d)⁻¹ := eq_inv_of_mul_eq_one_left he.symm
  rw [TransportGeneration.onGrade_eq, TransportGeneration.onGrade_eq, h2, map_inv₀, map_mul,
    map_intCast, h]
  by_cases hx : τ.gamma x = 0
  · simp [hx]
  field_simp

/-- Scaled reciprocation exchanges opposite roots, commutes with descent and
is injective on the root components. -/
theorem exists_opposite_map (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy W) (ht : C.Realizes t) (hz : t.Position z) :
    ∃ f : t.grade z 0 → Residues R k,
      (∀ x, f x ∈ t.grade z 0) ∧ (∀ x, (f x).1 = 0) ∧
      (∀ x (a b : R), D.datum.root b = -D.datum.root a → ((f x).2 b ≠ 0 ↔ x.val.2 a ≠ 0)) ∧
      (∀ x y, f x = f y → x.val.2 = y.val.2) := by
  classical
  obtain ⟨E,hE,-⟩ := splitModelGood_of_pieces splitWordModel splitSubsystem splitChartRank hp hr hw
  choose neg hn using C.exists_neg_root
  have hneg (τ : TameOperator k) (a : R) : neg (t.index τ a) = t.index τ (neg a) := by
    apply Subtype.ext
    apply D.datum.root.injective
    rw [hn, ← t.root, ← t.root, hn, map_neg]
  have hnn (a : R) : neg (neg a) = a := by
    apply Subtype.ext
    apply D.datum.root.injective
    rw [hn, hn, neg_neg]
  choose m hm using fun a : R => exists_bracket_normalized_opposite hp hr hw hE (hn a)
  let f : t.grade z 0 → Residues R k := fun x =>
    (0, fun a => ((m a : κ) * x.val.2 (neg a))⁻¹)
  refine ⟨f, ?_, fun _ => rfl, ?_, ?_⟩
  · intro x
    refine ⟨fun _ => rfl, ?_, fun τ χ => by simp [f], ?_⟩
    · intro a hd
      have he : rootDepth z 0 (neg a) = -rootDepth z 0 a := by simp [rootDepth,hn]
      simp [f, x.property.2.1 (neg a) (by simpa [he] using hd)]
    · intro τ a
      have h := ht.residue_opposite hz τ (hn a) (two_ne_zero_sep A hp hr a)
        (n' := m (t.index τ a)) (hm a).2.2.1 (by rw [← hneg]; exact (hm (t.index τ a)).2.2.1)
      simp only [f, hneg, x.property.2.2.2 τ (neg a)]
      have he : rootDepth z 0 a = -rootDepth z 0 (neg a) := by simp [rootDepth,hn]
      rw [he]
      exact invert_eq τ _ _ _ _ _ _ (hm a).2.1 (Units.ne_zero _) (Units.ne_zero _) h
        (x.property.2.1 _)
  · intro x a b hab
    have e : neg b = a := by
      apply Subtype.ext
      apply D.datum.root.injective
      rw [hn, hab, neg_neg]
    simp [f, e, (hm b).2.1]
  · intro x y h
    funext a
    have hh := congrArg (fun w : Residues R k => w.2 (neg a)) h
    change ((m (neg a) : κ) * x.val.2 (neg (neg a)))⁻¹ =
      ((m (neg a) : κ) * y.val.2 (neg (neg a)))⁻¹ at hh
    rw [hnn, inv_inj] at hh
    exact mul_left_cancel₀ (hm _).2.1 hh

/-- Occurrence in depth zero is preserved by taking the opposite root. -/
theorem Transport.Occurs.opposite (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy W) (ht : C.Realizes t) (hz : t.Position z)
    {a b : R} (h : t.Occurs z 0 a) (hab : D.datum.root b = -D.datum.root a) : t.Occurs z 0 b := by
  obtain ⟨f, hf, -, he, -⟩ := exists_opposite_map hp hr hw ht hz
  obtain ⟨x,hx,hxa⟩ := h
  exact ⟨_, hf ⟨x,hx⟩, (he ⟨x,hx⟩ a b hab).mpr hxa⟩

/-- There is an occurring root opposite any root occurring in depth zero. -/
theorem Transport.Occurs.exists_opposite (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hw : C.NormalizedBy W) (ht : C.Realizes t)
    (hz : t.Position z) {a : R} (h : t.Occurs z 0 a) :
    ∃ b : R, D.datum.root b = -D.datum.root a ∧ t.Occurs z 0 b := by
  obtain ⟨b, hb⟩ := C.exists_neg_root a
  exact ⟨b, hb, h.opposite hp hr hw ht hz hb⟩

end Langlands.Endoscopy.Weighted.Facet
