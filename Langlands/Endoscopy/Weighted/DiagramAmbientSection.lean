import Langlands.Endoscopy.Weighted.DiagramPrimitiveLabels
import Langlands.Endoscopy.Weighted.OrientedSection
import Langlands.Endoscopy.Weighted.SignedArguments

/-! # Restriction of the ambient and dual normalizer sections -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient
open Nonstandard DiagramRootSymmetry Principal
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (hb : T.θ.indexEquiv '' D.simple = D.simple)
  {Λ L : Type*} [Group Λ] [Group L]
  (a : DiagramRootSymmetry C Λ) (o : RootOrientation L D.I) (pull : Λ →* L)
  (hp : ∀ i, i ∈ o.pos ↔ a.positive (C.primitiveRestriction hb i).val)
  (ha : ∀ g i y, diagramRestriction C (o.act (pull g) i) y =
    diagramRestriction C i (a.act g⁻¹ y))

include hb in
theorem positive_of_chamber (y : G.Y)
    (h : ∀ i, i ∈ o.pos ↔ 0 < D.datum.root' i (C.g y))
    (h' : ∀ r : Roots C, a.positive r.val ↔ 0 < r.val y) (i : D.I) :
    i ∈ o.pos ↔ a.positive (C.primitiveRestriction hb i).val := by
  rw [h,h']
  change 0 < diagramRestriction C i y ↔ _
  rcases (C.primitive_eq hb (i := i)).mp rfl with he|he
  · rw [he]
  · rw [he]
    omega

/-- The projection for an ambient action compatible on the fixed lattice. -/
def ambientProjection (hb : T.θ.indexEquiv '' D.simple = D.simple)
    (hp : ∀ i, i ∈ o.pos ↔ a.positive (C.primitiveRestriction hb i).val)
    (ha : ∀ g i y, diagramRestriction C (o.act (pull g) i) y =
      diagramRestriction C i (a.act g⁻¹ y)) : a.orientation.Projection o pull where
  index := C.primitiveRestriction hb
  positive := hp
  equiv g i := by
    apply (C.primitive_eq hb).mpr
    rcases (C.primitive_eq hb (i := i)).mp rfl with h|h
    · left
      ext y
      rw [ha,h]
      rfl
    · right
      intro y
      rw [ha,h]
      rfl

include ha in
theorem multiple_move (g : Λ) (r : Roots C) : C.multiple (a.move g r) ↔ C.multiple r := by
  have forward (k : Λ) (x : Roots C) (h : C.multiple x) : C.multiple (a.move k x) := by
    obtain ⟨i,hi⟩ := h
    refine ⟨o.act (pull k) i, fun y => ?_⟩
    rw [ha,hi]
    rfl
  exact ⟨fun h => by simpa only [← a.move_mul, inv_mul_cancel, a.move_one] using forward g⁻¹ _ h,
    forward g r⟩

variable [Fintype D.I] {U J J' M : Type*} [CommGroup U] [Group J] [Group J'] [CommGroup M]
  [MulDistribMulAction L J] [MulDistribMulAction Λ J']
  {j : U →* J} {word : L → J} (m : J →* J') (hm : ∀ g x, m (pull g • x) = g • m x)
  {n : Λ → J'} (hn : ∀ g, m (word (pull g)) = n g)
  {K : Type*} [Field K] (k : M →* J') (ev : a.Pos → Kˣ →* M)
  (e : a.Pos → PinnedArgument.Row) (he : ∀ i, (e i).multiple ↔ C.multiple i.val)

include he in
private theorem outer_labels {t : D.I → U} (d : o.signs.Section (fun b => t b.val) j word)
    (u : a.Pos → U)
    (hprod : ∀ i : a.Pos, (∏ b with C.primitiveRestriction hb b = i.val, t b) =
      u i ^ WeilInversion.ambient (C.multiple i.val))
    (hu : ∀ i, m (j (u i)) = k (ev i (-1))) :
    ((C.ambientProjection a o pull hb hp ha).restriction (t := t) d m hm hn).Labels k
      (fun i => ev i ((e i).outerSign K)) := by
  rw [RootOrientation.Projection.labels_iff]
  intro i
  trans m (j (∏ b with C.primitiveRestriction hb b = i.val, t b))
  · apply congrArg m
    apply congrArg j
    apply congrArg (fun s : Finset D.I => ∏ b ∈ s, t b)
    congr 1
  rw [hprod,map_pow,map_pow,hu, PinnedArgument.Row.outerSign, propext (he i),map_pow,map_pow]

include he in
/-- In the geometric section the absolute labels are coroots at minus one. -/
theorem geometric_labels (f : D.datum.flip.rootSpan ℤ →+ Additive U)
    (d : o.signs.Section (fun b => (f (D.datum.flip.rootSpanMem ℤ b.val)).toMul) j word)
    (hu : ∀ i : a.Pos, m (j (f (∑ b ∈ C.lifts i.val, D.datum.flip.rootSpanMem ℤ b)).toMul) =
      k (ev i (-1))) :
    ((C.ambientProjection a o pull hb hp ha).restriction
      (t := fun b => (f (D.datum.flip.rootSpanMem ℤ b)).toMul) d m hm hn).Labels k
      (fun i => ev i ((e i).outerSign K)) := by
  apply C.outer_labels hb a o pull hp ha m hm hn k ev e he d
    (fun i => (f (∑ b ∈ C.lifts i.val, D.datum.flip.rootSpanMem ℤ b)).toMul)
  · exact fun i => C.primitive_coroot_product hb i.val f
  · exact hu

include he in
/-- The dual section uses the original root lattice. -/
theorem dual_labels (f : D.datum.rootSpan ℤ →+ Additive U)
    (d : o.signs.Section (fun b => (f (D.datum.rootSpanMem ℤ b.val)).toMul) j word)
    (hu : ∀ i : a.Pos, m (j (f (∑ b ∈ C.lifts i.val, D.datum.rootSpanMem ℤ b)).toMul) =
      k (ev i (-1))) :
    ((C.ambientProjection a o pull hb hp ha).restriction
      (t := fun b => (f (D.datum.rootSpanMem ℤ b)).toMul) d m hm hn).Labels k
      (fun i => ev i ((e i).outerSign K)) := by
  apply C.outer_labels hb a o pull hp ha m hm hn k ev e he d
    (fun i => (f (∑ b ∈ C.lifts i.val, D.datum.rootSpanMem ℤ b)).toMul)
  · exact fun i => C.primitive_root_product hb i.val f
  · exact hu

end Langlands.Endoscopy.Weighted.DiagramAmbient
