import Langlands.AlgebraicGeometry.AlgebraicSpace.AtlasPointTopology
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Points of families and descent along a smooth cover -/

noncomputable section
universe u v

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing Topology
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} {F : Presheaf B} {U T V : Over B}

/-- The point of the presheaf given by the fibre of an object. -/
def familyPoint (η : F.obj (op T)) : T.left → Points F :=
  chartPointMap (uliftYonedaEquiv.{u + 1}.symm η)

lemma familyPoint_map (i : V ⟶ T) (η : F.obj (op T)) (v : V.left) :
    familyPoint (F.map i.op η) v = familyPoint η (i.left v) := by
  unfold familyPoint
  rw [uliftYonedaEquiv_symm_map]
  exact chartPointMap_comp i _ v

lemma familyPoint_field (p : FieldPoint F) :
    familyPoint p.val (closedPoint p.field) = Quot.mk _ p :=
  chartPointMap_fieldPoint p

/-- The final topology for all scheme families of the presheaf. -/
@[instance_reducible]
def familyTopology (F : Presheaf B) : TopologicalSpace (Points F) :=
  ⨆ (T : Over B) (η : F.obj (op T)),
    TopologicalSpace.coinduced (familyPoint η) inferInstance

lemma continuous_familyPoint (η : F.obj (op T)) :
    Continuous[_, familyTopology F] (familyPoint η) := by
  rw [continuous_iff_coinduced_le]
  exact le_iSup_of_le T (le_iSup_of_le η le_rfl)

/-- A smooth cover of a test by schemes mapping to the chart, allowing
all witnesses of equality on the overlap to factor through the cover.
Uniqueness of factorization is not required for the presheaf of classes. -/
structure FamilyOverlap (ξ : F.obj (op U)) (η : F.obj (op T)) where
  scheme : Over B
  chart : scheme ⟶ U
  test : scheme ⟶ T
  smooth : Smooth test.left
  surjective : Surjective test.left
  eq : F.map chart.op ξ = F.map test.op η
  lift : ∀ {W : Over B} (a : W ⟶ U) (b : W ⟶ T), F.map a.op ξ = F.map b.op η →
    ∃ i : W ⟶ scheme, i ≫ chart = a ∧ i ≫ test = b

attribute [instance] FamilyOverlap.smooth FamilyOverlap.surjective

/-- A chart and covers of all its overlaps, as provided by a smooth scheme
atlas on a groupoid of families before taking isomorphism classes. -/
structure FamilyAtlas (F : Presheaf B) where
  chart : Over B
  obj : F.obj (op chart)
  cover : ∀ {T : Over B} (η : F.obj (op T)), FamilyOverlap obj η

namespace FamilyAtlas

variable (A : FamilyAtlas F)

lemma cover_eq (η : F.obj (op T)) (v : (A.cover η).scheme.left) :
    familyPoint A.obj ((A.cover η).chart.left v) = familyPoint η ((A.cover η).test.left v) := by
  rw [← familyPoint_map, ← familyPoint_map, (A.cover η).eq]

theorem surjective : Function.Surjective (familyPoint A.obj) := by
  intro x
  induction x using Quot.ind with
  | _ p =>
    obtain ⟨v, hv⟩ := (A.cover p.val).test.left.surjective (closedPoint p.field)
    exact ⟨(A.cover p.val).chart.left v, by rw [A.cover_eq, hv, familyPoint_field]⟩

/-- The final topology for all tests equals the quotient topology from the chart. -/
theorem isOpen_iff (O : Set (Points F)) :
    IsOpen[familyTopology F] O ↔ IsOpen (familyPoint A.obj ⁻¹' O) := by
  let : TopologicalSpace (Points F) := familyTopology F
  constructor
  · intro ho
    exact ho.preimage (continuous_familyPoint A.obj)
  · intro ho
    simp only [isOpen_iSup_iff, isOpen_coinduced]
    intro T η
    let D := A.cover η
    apply (D.test.left.isOpenMap.isQuotientMap D.test.left.continuous
      D.test.left.surjective).isOpen_preimage.mp
    have he : D.test.left ⁻¹' (familyPoint η ⁻¹' O) =
        D.chart.left ⁻¹' (familyPoint A.obj ⁻¹' O) := by
      ext v
      exact (congrArg (· ∈ O) (A.cover_eq η v)).symm.to_iff
    rw [he]
    exact ho.preimage D.chart.left.continuous

theorem isQuotientMap :
    @IsQuotientMap A.chart.left (Points F) _ (familyTopology F) (familyPoint A.obj) := by
  let := familyTopology F
  exact ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen (fun O => (A.isOpen_iff O).symm),
    A.surjective⟩

/-- An invariant on the chart takes the same value at both projections
of every point of the chart's overlap with itself. -/
def Invariant {D : Type v} (d : A.chart.left → D) : Prop :=
  ∀ w : (A.cover A.obj).scheme.left,
    d ((A.cover A.obj).chart.left w) = d ((A.cover A.obj).test.left w)

variable {D : Type v} {d : A.chart.left → D}

theorem Invariant.map_eq (hd : A.Invariant d) (a b : V ⟶ A.chart)
    (e : F.map a.op A.obj = F.map b.op A.obj) (v : V.left) : d (a.left v) = d (b.left v) := by
  obtain ⟨i, rfl, rfl⟩ := (A.cover A.obj).lift a b e
  exact hd (i.left v)

/-- Compute a value on a test by lifting a point to the smooth cover. -/
def onTest (d : A.chart.left → D) (η : F.obj (op T)) (t : T.left) : D :=
  let C := A.cover η
  d (C.chart.left (C.test.left.surjective t).choose)

private lemma map_comp_apply {W : Over B} (a : W ⟶ V) (b : V ⟶ T) (η : F.obj (op T)) :
    F.map (a ≫ b).op η = F.map a.op (F.map b.op η) := by
  rw [op_comp, F.map_comp]
  rfl

theorem onTest_eq (hd : A.Invariant d) (η : F.obj (op T)) (a : V ⟶ A.chart) (b : V ⟶ T)
    (e : F.map a.op A.obj = F.map b.op η) (v : V.left) :
    A.onTest d η (b.left v) = d (a.left v) := by
  let C := A.cover η
  let x := (C.test.left.surjective (b.left v)).choose
  have hx : C.test.left x = b.left v := (C.test.left.surjective _).choose_spec
  obtain ⟨z, h₁, h₂⟩ := Scheme.Pullback.exists_preimage_pullback x v hx
  let W : Over B := Over.mk (pullback.fst C.test.left b.left ≫ C.scheme.hom)
  let i : W ⟶ C.scheme := Over.homMk (pullback.fst C.test.left b.left) rfl
  let j : W ⟶ V := Over.homMk (pullback.snd C.test.left b.left) (by
    change _ = pullback.fst C.test.left b.left ≫ C.scheme.hom
    rw [← Over.w b, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w])
  have hij : i ≫ C.test = j ≫ b := Over.OverMorphism.ext pullback.condition
  have h : F.map (i ≫ C.chart).op A.obj = F.map (j ≫ a).op A.obj := by
    rw [map_comp_apply, C.eq, ← map_comp_apply, hij, map_comp_apply, map_comp_apply j a, e]
  have h' := Invariant.map_eq A hd _ _ h z
  change d (C.chart.left (pullback.fst C.test.left b.left z)) =
    d (a.left (pullback.snd C.test.left b.left z)) at h'
  rw [h₁, h₂] at h'
  exact h'

lemma onTest_map (hd : A.Invariant d) (η : F.obj (op T)) (f : V ⟶ T) (v : V.left) :
    A.onTest d (F.map f.op η) v = A.onTest d η (f.left v) := by
  let C := A.cover (F.map f.op η)
  obtain ⟨x, rfl⟩ := C.test.left.surjective v
  rw [A.onTest_eq hd _ _ _ C.eq]
  exact (A.onTest_eq hd η C.chart (C.test ≫ f) (by rw [C.eq, map_comp_apply]) x).symm

lemma onTest_chart (hd : A.Invariant d) (u : A.chart.left) :
    A.onTest d A.obj u = d u :=
  A.onTest_eq hd A.obj (𝟙 _) (𝟙 _) rfl u

/-- Descent to field-valued points modulo common field extensions. -/
def descend (hd : A.Invariant d) : Points F → D :=
  Quot.lift (fun p : FieldPoint F => A.onTest d p.val (closedPoint p.field)) (by
    rintro p q ⟨Ω, _, i, j, h, e⟩
    let g : p.extendTest i ⟶ Over.mk q.base := Over.homMk (Spec.map (CommRingCat.ofHom j)) h
    have hp : (p.extendMap i).left (closedPoint Ω) = closedPoint p.field :=
      @Subsingleton.elim (Spec (CommRingCat.of p.field)) _ _ _
    have hq : g.left (closedPoint Ω) = closedPoint q.field :=
      @Subsingleton.elim (Spec (CommRingCat.of q.field)) _ _ _
    rw [← hp, ← hq]
    exact (A.onTest_map hd p.val (p.extendMap i) (closedPoint Ω)).symm.trans
      ((congrArg (fun y => A.onTest d y (closedPoint Ω)) e).trans
        (A.onTest_map hd q.val g (closedPoint Ω))))

lemma descend_apply (hd : A.Invariant d) (η : F.obj (op T)) (t : T.left) :
    A.descend hd (familyPoint η t) = A.onTest d η t := by
  let i : Over.mk (T.left.fromSpecResidueField t ≫ T.hom) ⟶ T :=
    Over.homMk (T.left.fromSpecResidueField t) rfl
  change A.onTest d (F.map i.op η) (closedPoint (T.left.residueField t)) = _
  exact (A.onTest_map hd η i (closedPoint (T.left.residueField t))).trans
    (congrArg (A.onTest d η) (T.left.fromSpecResidueField_apply t _))

@[simp] theorem descend_chart (hd : A.Invariant d) (u : A.chart.left) :
    A.descend hd (familyPoint A.obj u) = d u := by
  rw [A.descend_apply, A.onTest_chart hd]

theorem continuous_descend [TopologicalSpace D] (hd : A.Invariant d) (hc : Continuous d) :
    Continuous[familyTopology F, _] (A.descend hd) := by
  apply continuous_def.mpr
  intro O ho
  apply (A.isOpen_iff _).mpr
  simpa only [← Set.preimage_comp, Function.comp_def, A.descend_chart] using
    (show IsOpen (d ⁻¹' O) from ho.preimage hc)

theorem descend_unique (hd : A.Invariant d) (f : Points F → D)
    (hf : ∀ u, f (familyPoint A.obj u) = d u) : f = A.descend hd := by
  funext x
  obtain ⟨u, rfl⟩ := A.surjective x
  rw [hf, A.descend_chart]

end FamilyAtlas
end Langlands.Ngo.Hitchin
