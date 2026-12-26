import Langlands.Endoscopy.Weighted.DiagramAlignedSections

/-! # Invariance of the numerical rows of the signed argument calculation -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Principal WeylCup DiagramRootSymmetry
open scoped Classical

namespace RootSigns.Coordinates
variable {Λ : Type} [Group Λ] {I K M N : Type*} [CommGroup K] [CommGroup M] [CommGroup N]
  {s : RootSigns Λ I} {Z : TorusComplex Λ M N} {δ : Λ →* MulAut K} (c : s.Coordinates δ Z)

/-- Tests against an invariant element of order dividing two are constant
on signed orbits whenever the point is fixed modulo the differential. -/
theorem test_back (v : N) (hv : ∀ g, ∃ u, Z.d u = v⁻¹ * Z.act₁ g v) (g : Λ) (i : I)
    (t : K) (ht : t⁻¹ = t) (hd : δ g t = t) :
    c.root (s.back g i) v = t ↔ c.root i v = t := by
  obtain ⟨u,hu⟩ := hv g
  have h := c.kills i u
  rw [hu, map_mul,map_inv,inv_mul_eq_one] at h
  rw [h,c.root_eq]
  have he : δ g (c.root (s.back g i) v) = t ↔ c.root (s.back g i) v = t :=
    (congrArg (fun x => δ g (c.root (s.back g i) v) = x) hd.symm).to_iff.trans (δ g).injective.eq_iff
  split
  · rw [inv_eq_iff_eq_inv, ht, he]
  · exact he.symm
end RootSigns.Coordinates

namespace PinnedArgument.Row
variable {F : Type*} [Field F]

/-- Data read from the two point coordinates and the fibre of the restriction. -/
structure Reads (e : Row) (m : Prop) (d : ℕ) (x : Fˣ) (z : ℂˣ) : Prop where
  multiple : e.multiple ↔ m
  scale : e.scale = if x = -1 ∧ 2 ∣ d then d / 2 else d
  adjustment : e.adjustment = if restrictedRootCase (decide m) z = .squared then 2 else 1

theorem Reads.eq {e e' : Row} {m m' : Prop} {d d' : ℕ} {x x' : Fˣ} {z z' : ℂˣ}
    (h : e.Reads m d x z) (h' : e'.Reads m' d' x' z') (hm : m ↔ m') (hd : d = d')
    (hx : x = -1 ↔ x' = -1) (hz : z = 1 ↔ z' = 1) (hn : z = -1 ↔ z' = -1) : e = e' := by
  have ha := propext (h.multiple.trans (hm.trans h'.multiple.symm))
  have hb : e.scale = e'.scale := by simp only [h.scale,h'.scale,hd,hx]
  have hc : e.adjustment = e'.adjustment := by
    rw [h.adjustment,h'.adjustment]
    by_cases hm' : m' <;> simp [restrictedRootCase,hm,hz,hn,hm']
  cases e
  cases e'
  simp only [Row.mk.injEq]
  exact ⟨ha,hb,hc⟩
end PinnedArgument.Row

namespace DiagramRootSymmetry
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {Λ : Type} [Group Λ] (a : DiagramRootSymmetry C Λ)

/-- An action lifting to permutations of absolute roots, without choosing
a simultaneous lift of the whole group. -/
def Lifts : Prop := ∀ g, ∃ f : Equiv.Perm D.I, ∀ i y,
  diagramRestriction C (f i) y = diagramRestriction C i (a.act g y)

variable [Fintype D.I] (ha : a.Lifts)

include ha in
theorem fibre_back (g : Λ) (i : a.Pos) :
    (C.lifts (a.orientation.signs.back g i).val).card = (C.lifts i.val).card ∧
      (C.multiple (a.orientation.signs.back g i).val ↔ C.multiple i.val) := by
  obtain ⟨f,hf⟩ := ha g
  let neg : D.I → D.I := fun j => D.datum.reflectionPerm j j
  have hn : Function.Involutive neg := by
    intro j
    apply D.datum.root.injective
    have he (b : D.I) : D.datum.root (neg b) = -D.datum.root b := by
      unfold neg
      rw [RootPairing.root_reflectionPerm,RootPairing.reflection_apply_self]
    rw [he,he,neg_neg]
  let e : Equiv.Perm D.I := if a.orientation.signs.neg g i then f.trans hn.toPerm else f
  let r := (a.orientation.signs.back g i).val
  have eq (b : D.I) (n : ℤ) : (∀ y, diagramRestriction C (e b) y = n * r.val y) ↔
      ∀ y, diagramRestriction C b y = n * i.val.val y := by
    have aux : (∀ y, diagramRestriction C b (a.act g y) = n * i.val.val (a.act g y)) ↔
        ∀ y, diagramRestriction C b y = n * i.val.val y := by
      refine ⟨fun h y => ?_,fun h y => h _⟩
      have hy : a.act g (a.act g⁻¹ y) = y := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
      simpa only [hy] using h (a.act g⁻¹ y)
    rw [← aux]
    unfold e r
    rw [a.back]
    split
    · change (∀ y, diagramRestriction C (D.datum.reflectionPerm (f b) (f b)) y =
        n * (-(i.val.val.comp (a.act g))) y) ↔ _
      simp only [diagramRestriction_opposite,LinearMap.neg_apply,hf,LinearMap.comp_apply,mul_neg,
        neg_inj]
    · simp only [hf,LinearMap.comp_apply]
  constructor
  · symm
    apply Finset.card_equiv e
    intro b
    rw [C.mem_lifts,C.mem_lifts]
    simpa only [one_mul,← LinearMap.ext_iff] using (eq b 1).symm
  · constructor
    · rintro ⟨j,hj⟩
      obtain ⟨b,rfl⟩ := e.surjective j
      exact ⟨b,(eq b 2).mp hj⟩
    · rintro ⟨b,hb⟩
      exact ⟨e b,(eq b 2).mpr hb⟩

variable {F : Type} [Field F]
  {M N M' N' : Type*} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {Z : TorusComplex Λ M N} {Z' : TorusComplex Λ M' N'}
  {δ : Λ →* MulAut Fˣ} (c : a.orientation.Evaluation δ Z)
  (c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z')

include ha in
theorem rows_back (e : a.Pos → PinnedArgument.Row) (v : N) (v' : N')
    (he : ∀ i, (e i).Reads (C.multiple i.val) (C.lifts i.val).card
      (c.coordinates.root i v) (c'.coordinates.root i v'))
    (hv : ∀ g, ∃ u, Z.d u = v⁻¹ * Z.act₁ g v) (hv' : ∀ g, ∃ u, Z'.d u = v'⁻¹ * Z'.act₁ g v')
    (hd : ∀ g, δ g (-1) = -1) (g : Λ) (i : a.Pos) : e (a.orientation.signs.back g i) = e i := by
  obtain ⟨hd',hm⟩ := a.fibre_back ha g i
  exact (he _).eq (he _) hm hd' (c.coordinates.test_back v hv g i (-1) (by simp) (hd g))
    (c'.coordinates.test_back v' hv' g i 1 (by simp) rfl)
    (c'.coordinates.test_back v' hv' g i (-1) (by simp) rfl)

end DiagramRootSymmetry
end Langlands.Endoscopy.Weighted
