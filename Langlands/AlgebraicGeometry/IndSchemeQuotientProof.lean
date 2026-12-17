import Langlands.AlgebraicGeometry.IndSchemeQuotient
import Langlands.AlgebraicGeometry.IndSchemeContinuityProof
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! # Descent of openness on geometric points -/

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.IndSchemePresentation

namespace SmoothLift

variable {K : Type u} [Field K] [IsAlgClosed K]
local notation "k₀" => CommRingCat.of K
local notation "A₀" => CommAlgCat.of K K

private theorem liftScheme {X Y : Scheme.{u}} (j : Y ⟶ X) [LocallyOfFiniteType j]
    (x : Spec k₀ ⟶ X) {V : Set Y} (hV : IsOpen V)
    (hx : x (IsLocalRing.closedPoint K) ∈ j '' V) :
    ∃ y : Spec k₀ ⟶ Y, y ≫ j = x ∧ y (IsLocalRing.closedPoint K) ∈ V := by
  obtain ⟨y, hy, he⟩ := hx
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := x)
    y (IsLocalRing.closedPoint K) he
  let p := pullback.fst j x
  have : JacobsonSpace (pullback j x).carrier :=
    LocallyOfFiniteType.jacobsonSpace (pullback.snd j x)
  have ho : IsOpen (p ⁻¹' V) := hV.preimage p.continuous
  obtain ⟨w, hw, hclosed⟩ := nonempty_inter_closedPoints (Z := p ⁻¹' V)
    ⟨z, show p z ∈ V from hz.symm ▸ hy⟩ ho.isLocallyClosed
  change IsClosed {w} at hclosed
  refine ⟨pointOfClosedPoint (pullback.snd j x) w hclosed ≫ pullback.fst j x, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, pointOfClosedPoint_comp, Category.id_comp]
  · change p (pointOfClosedPoint (pullback.snd j x) w hclosed (IsLocalRing.closedPoint K)) ∈ V
    exact (pointOfClosedPoint_apply (pullback.snd j x) w hclosed
      (IsLocalRing.closedPoint K)).symm ▸ (show p w ∈ V from hw)

/-- A rational point in the image of an open set can be lifted to a rational
point of that open set under a morphism locally of finite type. -/
theorem liftInOpen {X Y : Over (Spec (CommRingCat.of K))}
    (j : Y ⟶ X) [LocallyOfFiniteType j.left]
    (x : (algSpec k₀).obj (op A₀) ⟶ X) {V : Set Y.left} (hV : IsOpen V)
    (hx : x.left (IsLocalRing.closedPoint K) ∈ j.left '' V) :
    ∃ y : (algSpec k₀).obj (op A₀) ⟶ Y, y ≫ j = x ∧ y.left (IsLocalRing.closedPoint K) ∈ V := by
  obtain ⟨y, hy, hv⟩ := liftScheme (K := K) j.left x.left hV hx
  refine ⟨Over.homMk y ?_, Over.OverMorphism.ext hy, hv⟩
  rw [← Over.w j]
  exact (Category.assoc y j.left X.hom).symm.trans
    ((congrArg (· ≫ X.hom) hy).trans (Over.w x))

private theorem affine_neighborhood {k : CommRingCat.{u}} (X : Over (Spec k)) (x : X.left) :
    ∃ (A : CommAlgCat.{u} k) (j : (algSpec k).obj (op A) ⟶ X),
      IsOpenImmersion j.left ∧ x ∈ Set.range j.left := by
  obtain ⟨i, y, rfl⟩ := X.left.affineCover.exists_eq x
  let f := X.left.affineCover.f i
  let U : Over (Spec k) := Over.mk (f ≫ X.hom)
  have h : (algSpec k).essImage U := essImage_algSpec.mpr (by
    change IsAffine (X.left.affineCover.X i)
    infer_instance)
  let e : (algSpec k).obj (op h.witness.unop) ≅ U := h.getIso
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  refine ⟨h.witness.unop, e.hom ≫ Over.homMk f rfl, ?_, ?_⟩
  · change IsOpenImmersion (e.hom.left ≫ f)
    infer_instance
  · refine ⟨e.inv.left y, ?_⟩
    change (e.inv.left ≫ e.hom.left ≫ f) y = f y
    rw [← Category.assoc, ← Over.comp_left, e.inv_hom_id, Over.id_left, Category.id_comp]

variable {F G : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F)
    (Q : IndSchemePresentation (k := CommRingCat.of K) G) (α : F ⟶ G)
    (h : HasSmoothLocalLifts (k := CommRingCat.of K) α)

include h in
theorem surjective : Function.Surjective (α.app A₀) := by
  intro x
  obtain ⟨B, f, hsm, hs, y, hy⟩ := h A₀ x
  let j := (algSpec k₀).map f.op
  obtain ⟨b, hb⟩ := hs.surj (IsLocalRing.closedPoint K)
  obtain ⟨a, ha, -⟩ := liftInOpen j (𝟙 _) isOpen_univ ⟨b, Set.mem_univ b, hb⟩
  let g : B ⟶ A₀ := (algSpec.fullyFaithful.preimage a).unop
  have hg : (algSpec k₀).map g.op = a := algSpec.fullyFaithful.map_preimage a
  have hfg : f ≫ g = 𝟙 A₀ := by
    apply Quiver.Hom.op_inj
    apply algSpec.fullyFaithful.map_injective
    rw [op_comp, Functor.map_comp, hg, op_id, (algSpec k₀).map_id]
    exact ha
  refine ⟨F.map g y, ?_⟩
  rw [α.naturality_apply, hy]
  change (G.map f ≫ G.map g) x = x
  rw [← G.map_comp, hfg, G.map_id]
  rfl

omit [IsAlgClosed K] in
include h in
private theorem chart (n : ℕ) (x : Q.StagePoints n) :
    ∃ (B : CommAlgCat.{u} K) (j : (algSpec k₀).obj (op B) ⟶ Q.X n),
      Smooth j.left ∧ Q.stageValue n x ∈ Set.range j.left ∧
      ∃ y : F.obj B, α.app B y = Q.points n B j := by
  obtain ⟨A, i, hi, t, ht⟩ := affine_neighborhood (Q.X n) (Q.stageValue n x)
  obtain ⟨B, f, hsm, hs, y, hy⟩ := h A (Q.points n A i)
  obtain ⟨b, hb⟩ := hs.surj t
  refine ⟨B, (algSpec k₀).map f.op ≫ i, ?_, ⟨b, ?_⟩, y, hy.trans (Q.natural n f i)⟩
  · rw [Over.comp_left]
    infer_instance
  · exact (congrArg i.left hb).trans ht

include h in
private theorem descendOpen (U : Set (G.obj A₀))
    (hU : @IsOpen _ P.geometricTopology (α.app A₀ ⁻¹' U)) :
    @IsOpen _ Q.geometricTopology U := by
  unfold geometricTopology at hU ⊢
  apply isOpen_iSup_iff.mpr
  intro n
  let _ := TopologicalSpace.induced (Q.stageValue n) inferInstance
  change IsOpen (Q.points n A₀ ⁻¹' U)
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨B, j, hj, hxy, z, hz⟩ := chart Q α h n x
  obtain ⟨m, l, hl⟩ := P.exhaustive B z
  obtain ⟨W, hW, hw⟩ := isOpen_iSup_iff.mp hU m
  let V := l.left ⁻¹' W
  have ho : IsOpen V := hW.preimage l.left.continuous
  have test (y : (algSpec k₀).obj (op A₀) ⟶ (algSpec k₀).obj (op B)) :
      y.left (IsLocalRing.closedPoint K) ∈ V ↔ Q.points n A₀ (y ≫ j) ∈ U := by
    let g : B ⟶ A₀ := (algSpec.fullyFaithful.preimage y).unop
    have hg : (algSpec k₀).map g.op = y := algSpec.fullyFaithful.map_preimage y
    have he : α.app A₀ (P.points m A₀ (y ≫ l)) = Q.points n A₀ (y ≫ j) := by
      rw [← hg, ← P.natural, hl, α.naturality_apply, hz, Q.natural]
    rw [← he]
    exact Set.ext_iff.mp hw (y ≫ l)
  refine ⟨Q.stageValue n ⁻¹' (j.left '' V), ?_, ⟨j.left '' V, j.left.isOpenMap V ho, rfl⟩, ?_⟩
  · intro x' hx'
    obtain ⟨y, rfl, hy⟩ := liftInOpen j x' ho hx'
    exact (test y).mp hy
  · obtain ⟨t, ht⟩ := hxy
    obtain ⟨y, rfl, -⟩ := liftInOpen j x isOpen_univ ⟨t, Set.mem_univ t, ht⟩
    exact ⟨_, (test y).mpr hx, rfl⟩

end SmoothLift

/-- The final topology descends along smooth local lifts on affine tests. -/
theorem geometricQuotient : GeometricQuotientStatement.{u,v} := by
  intro K _ _ F G P Q α h
  let _ := P.geometricTopology
  let _ := Q.geometricTopology
  refine (_root_.Topology.isQuotientMap_iff _).mpr ⟨?_, SmoothLift.surjective α h⟩
  exact _root_.Topology.isCoinducing_iff.mpr fun U =>
    ⟨SmoothLift.descendOpen P Q α h U, fun hU => hU.preimage ((geometricContinuity P).1 Q α)⟩

end Langlands.IndSchemePresentation
