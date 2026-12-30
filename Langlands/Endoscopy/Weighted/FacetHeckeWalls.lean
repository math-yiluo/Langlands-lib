import Langlands.Endoscopy.Weighted.FacetHeckeFiltration
import Langlands.Endoscopy.Weighted.FacetIwahoriMotion

/-! # Transport of walls by lifted motions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 15000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ v w : ToralPoint D ℚ} {a : R} {d : ℚ}

namespace Transport

/-- A common motion takes each segment of positions onto the segment of its images. -/
theorem iwahoriWeyl_image_segment (n : t.iwahoriWeyl v₀) (hv : t.Position v) (hw : t.Position w) :
    n.val '' segment ℚ v w = segment ℚ (n.val v) (n.val w) := by
  rw [segment_eq_image', segment_eq_image', Set.image_image]
  exact Set.image_congr fun s _ => iwahoriWeyl_affine n hv hw s

/-- An occurring root is detected by a grade vector supported entirely at the
same relative weight. -/
theorem Occurs.exists_supported (ha : t.Occurs v d a) (hv : t.Position v) :
    ∃ z : t.grade v d, z.val.2 a ≠ 0 ∧ ∀ y, t.Position y →
      z.val ∈ t.filtration v y d (d + (y - v) (D.datum.root a)) := by
  classical
  obtain ⟨z, ⟨-, hden, -, hroot⟩, hne⟩ := ha
  let keep (b : R) := ∀ y, t.Position y →
    (y - v) (D.datum.root a) = (y - v) (D.datum.root b)
  have hkeep (τ : TameOperator k) (b : R) : keep (t.index τ b) ↔ keep b := by
    unfold keep
    refine forall_congr' fun y => forall_congr' fun hy => ?_
    simp only [LinearMap.sub_apply]
    constructor <;> intro h <;> linarith [hv τ b, hy τ b]
  let x : Residues R k := (0, fun b => if keep b then z.2 b else 0)
  have hx : x ∈ t.grade v d := by
    refine ⟨fun _ => rfl, fun b h => ?_, fun τ χ => ?_, fun τ b => ?_⟩
    · simp [x, hden b h]
    · simp [x]
    · by_cases h : keep b
      · simp only [x, ite_eq_left h, ite_eq_left ((hkeep τ b).mpr h), hroot τ b]
      · simp [x, h, hkeep]
  have haa : keep a := fun _ _ => rfl
  refine ⟨⟨x, hx⟩, by simpa [x, haa] using hne, fun y hy => ⟨hx, fun _ => rfl, ?_⟩⟩
  intro b hb
  have h : keep b := by
    by_contra hn
    exact hb (by simp [x, hn])
  exact le_of_eq (congrArg (d + ·) (h y hy))

/-- Under a bijection transporting cuts by a common motion, a nonconstant root
occurring in a grade is carried to a root of exactly the same relative weight. -/
theorem Sends.exists_root {n : t.iwahoriWeyl v₀}
    {τ : ∀ d, t.grade v d ≃+ t.grade (n.val v) d}
    (hτ : t.Sends n (fun d z => τ d z)) (hv : t.Position v) (ha : t.Occurs v d a)
    (hne : ∃ y, t.Position y ∧ y (D.datum.root a) ≠ v (D.datum.root a)) :
    ∃ b : R, t.Occurs (n.val v) d b ∧ ∀ y, t.Position y →
      (n.val y - n.val v) (D.datum.root b) = (y - v) (D.datum.root a) := by
  obtain ⟨z, hz, hs⟩ := ha.exists_supported hv
  have ht (y) (hy : t.Position y) := (hτ y hy d _ z).mp (hs y hy)
  obtain ⟨y, hy, hne⟩ := hne
  have hpos : ∃ p, t.Position p ∧ 0 < (p - v) (D.datum.root a) := by
    rcases hne.lt_or_gt with h | h
    · refine ⟨_, hv.affine hy (-1), ?_⟩
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
      linarith
    · exact ⟨y, hy, sub_pos.mpr h⟩
  obtain ⟨p, hp, hpos⟩ := hpos
  have htor := (ht p hp).2.1 (lt_add_of_pos_right d hpos)
  have hb : ∃ b : R, (τ d z).val.2 b ≠ 0 := by
    by_contra! he
    have hzero : τ d z = 0 := Subtype.ext (Prod.ext htor (funext he))
    have hz' := (map_eq_zero_iff (τ d) (τ d).injective).mp hzero
    exact hz (by rw [hz']; rfl)
  obtain ⟨b, hb⟩ := hb
  refine ⟨b, ⟨_, (τ d z).property, hb⟩, fun u hu => ?_⟩
  have lo (q) (hq : t.Position q) : (q - v) (D.datum.root a) ≤
      (n.val q - n.val v) (D.datum.root b) :=
    (add_le_add_iff_left d).mp ((ht q hq).2.2 b hb)
  have hi := lo _ (hv.affine hu (-1))
  rw [iwahoriWeyl_affine n hv hu, add_sub_cancel_left, add_sub_cancel_left,
    neg_one_smul, neg_one_smul, LinearMap.neg_apply, LinearMap.neg_apply, neg_le_neg_iff] at hi
  exact le_antisymm hi (lo u hu)

end Transport

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {g : rationalPoints C.G} {n : t.iwahoriWeyl v₀}

namespace Chart.Lifts

/-- The grade bijections induced by the lifting element carry all the cuts. -/
theorem sends (hn : C.Lifts t n g) (ht : C.Realizes t) (f : C.Coordinates) (hv : t.Position v) :
    ∃ τ : ∀ d, t.grade v d ≃+ t.grade (n.val v) d, t.Sends n (fun d z => τ d z) := by
  have h := (hn v hv).gradedMotion ht hv (Transport.position_iwahoriWeyl n hv) f
  refine ⟨(hn v hv).gradeMap ht hv (Transport.position_iwahoriWeyl n hv) f, ?_⟩
  exact Coordinates.GradedTranslation.sends ⟨h.carries.bounds, h.lattice, h.leading⟩
    (fun d => ht.leading_range d hv f) hn

/-- Inverse lifts transport positions by the inverse permutation. -/
theorem inverse (hn : C.Lifts t n g) : C.Lifts t (n⁻¹ : t.iwahoriWeyl v₀) g⁻¹ := by
  intro u hu
  have he := (hn _ (Transport.position_iwahoriWeyl n⁻¹ hu)).symm
  change C.Carries (n.val (n.val.symm u)) (n.val.symm u) g⁻¹ at he
  rw [Equiv.apply_symm_apply] at he
  exact he

/-- The lift carries walls onto walls. -/
theorem isWall_image (hn : C.Lifts t n g) (ht : C.Realizes t) (f : C.Coordinates)
    {H : Set (ToralPoint D ℚ)} (hH : t.IsWall H) : t.IsWall (n.val '' H) := by
  obtain ⟨a, c, rfl, ⟨v, ⟨hv, hv'⟩, ha⟩, y, hy, hy'⟩ := hH
  obtain ⟨τ, hτ⟩ := hn.sends ht f hv
  obtain ⟨b, hb, he⟩ := Transport.Sends.exists_root (τ := τ) hτ hv ha
    ⟨y, hy, fun h => hy' ⟨hy, h.trans hv'⟩⟩
  have eq (z) (hz : t.Position z) : n.val z (D.datum.root b) = n.val v (D.datum.root b) ↔
      z (D.datum.root a) = c := by
    rw [← sub_eq_zero, ← LinearMap.sub_apply, he z hz, LinearMap.sub_apply, hv', sub_eq_zero]
  refine ⟨b, n.val v (D.datum.root b), ?_, ⟨n.val v, ⟨v, ⟨hv, hv'⟩, rfl⟩, hb⟩,
    n.val y, Transport.position_iwahoriWeyl n hy, ?_⟩
  · ext x
    obtain ⟨z, rfl⟩ := n.val.surjective x
    rw [n.val.injective.mem_set_image]
    constructor
    · rintro ⟨hz, h⟩
      exact ⟨Transport.position_iwahoriWeyl n hz, (eq z hz).mpr h⟩
    · rintro ⟨hz, h⟩
      have hu : t.Position z := by
        have hu : t.Position (n.val.symm (n.val z)) := Transport.position_iwahoriWeyl n⁻¹ hz
        rwa [Equiv.symm_apply_apply] at hu
      exact ⟨hu, (eq z hu).mp h⟩
  · rwa [n.val.injective.mem_set_image]

theorem regular_iff (hn : C.Lifts t n g) (ht : C.Realizes t) (f : C.Coordinates)
    (hv : t.Position v) : t.Regular (n.val v) ↔ t.Regular v := by
  constructor
  · exact fun h => ⟨hv, fun H hH hvH => h.2 _ (hn.isWall_image ht f hH) ⟨v, hvH, rfl⟩⟩
  · refine fun h => ⟨Transport.position_iwahoriWeyl n hv, fun H hH hvH => ?_⟩
    exact h.2 _ (hn.inverse.isWall_image ht f hH) ⟨_, hvH, n.val.symm_apply_apply v⟩

theorem sameAlcove_iff (hn : C.Lifts t n g) (ht : C.Realizes t) (f : C.Coordinates)
    (hv : t.Position v) (hw : t.Position w) :
    t.SameAlcove (n.val v) (n.val w) ↔ t.SameAlcove v w := by
  rw [Transport.SameAlcove, ← Transport.iwahoriWeyl_image_segment n hv hw]
  constructor
  · rintro h H hH ⟨x, hx, hx'⟩
    exact h _ (hn.isWall_image ht f hH) ⟨_, ⟨x, hx, rfl⟩, ⟨x, hx', rfl⟩⟩
  · rintro h H hH ⟨_, ⟨x, hx, rfl⟩, hx'⟩
    exact h _ (hn.inverse.isWall_image ht f hH) ⟨x, hx, _, hx', n.val.symm_apply_apply x⟩

end Chart.Lifts
end Langlands.Endoscopy.Weighted.Facet
