import Langlands.Global.NumberFieldAlmostAllLocalPoints
import Langlands.Global.AdelicFixedModelLocalProductTopology
import Langlands.Global.AdelicFixedModelCocone
import Langlands.Global.AdelicGenericFiberPoints
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.AlgebraicGeometry.PointTopology.LocalProductPointComparisonProof
import Langlands.GroupScheme.ConjugacyTransporter
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHasseKernel

/-! # Adelic points of a conjugacy transporter -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry NumberField IsDedekindDomain
open Langlands.AlgebraicGeometry.PointTopology
open scoped Langlands.Global.FixedModelLocalProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

universe u

namespace Langlands.Global

/-- For a smooth, separated, quasi-compact and geometrically connected number-field scheme,
points over all completions give a point over the full adele ring. -/
theorem nonempty_numberFieldAdelePoints_of_local (F : Type u) [Field F] [NumberField F]
    (X : Over (Spec (CommRingCat.of F)))
    [Smooth X.hom] [GeometricallyConnected X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
    (hlocal : ∀ i : Place F, Nonempty (RingPoint F X (placeCompletion F i))) :
    Nonempty (NumberFieldAdelePoints F X) := by
  classical
  obtain ⟨S, M, hRft, hsm, hqc, hsep, hconn, ⟨e⟩⟩ :=
    exists_numberFieldSmoothConnectedModel F X
  let C : Type u := ((S : Set (FinitePlace F)).integer F)
  let : Algebra.FiniteType ℤ C := hRft
  let : Smooth M.hom := hsm
  let : QuasiCompact M.hom := hqc
  let : IsSeparated M.hom := hsep
  let : GeometricallyConnected M.hom := hconn
  let B : Over (Spec (CommRingCat.of C)) := Over.mk (𝟙 _)
  let : LocallyOfFiniteType B.hom := by dsimp [B]; infer_instance
  let : CompactSpace B.left := by dsimp [B]; infer_instance
  let f : M ⟶ B := Over.homMk M.hom (by simp [B])
  let lifts := numberFieldComponentAlmostAllIntegralPointLifts
    Langlands.AlgebraicGeometry.uniformLangWeil F C B M f
    (locallyOfFiniteType_toSpecULiftZ_of_over C B) inferInstance
    hsm hsep hqc hconn
  let T : AdelicLevelIndexAbove S := ⟨S ∪ lifts.1, Finset.subset_union_left⟩
  let : Algebra C F := ((S : Set (FinitePlace F)).integer F).toSubring.subtype.toAlgebra
  let hA : (i : NumberFieldLevelFactorIndex F T.val) →
      Algebra C (NumberFieldLevelFactor F T.val i) :=
    FixedModelLocalProduct.numberFieldFactorAlgebra F S T
  let localPoint (i : NumberFieldLevelFactorIndex F T.val) :
      RingPoint C M (NumberFieldLevelFactor F T.val i) := by
    cases i with
    | inl v =>
      letI : Algebra C (InfiniteCompletion F v) := hA (.inl v)
      haveI : @IsScalarTower C F (InfiniteCompletion F v) Algebra.toSMul Algebra.toSMul
          Algebra.toSMul :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      exact (ringPointBaseChangeEquiv C F (InfiniteCompletion F v) M).symm
        ((hlocal (.inl v)).some ≫ e.inv)
    | inr j =>
      cases j with
      | inl v =>
        letI : Algebra C (FiniteCompletion F v.1) := hA (.inr (.inl v))
        haveI : @IsScalarTower C F (FiniteCompletion F v.1) Algebra.toSMul Algebra.toSMul
          Algebra.toSMul :=
          IsScalarTower.of_algebraMap_eq fun _ => rfl
        exact (ringPointBaseChangeEquiv C F (FiniteCompletion F v.1) M).symm
          ((hlocal (.inr v.1)).some ≫ e.inv)
      | inr v =>
        have hv : v.1 ∉ lifts.1 := fun h => v.2 (Finset.mem_union_right S h)
        letI : Algebra C (v.1.adicCompletionIntegers F) := hA (.inr (.inr v))
        let p : RingPoint C B (v.1.adicCompletionIntegers F) :=
          Over.homMk (ringTest C (v.1.adicCompletionIntegers F)).hom (by simp [B])
        exact (lifts.2 v.1 hv p).1
  have : CompactSpace M.left := QuasiCompact.compactSpace_of_compactSpace M.hom
  obtain ⟨p, _⟩ := localProductPointMap_surjective C (NumberFieldLevelFactor F T.val) M
    (localFactorPointEquiv C (NumberFieldLevelFactor F T.val) M localPoint)
  let q : RingPoint C M (numberFieldAdeleLevelOver F S T) :=
    p.changeRing (FixedModelLocalProduct.numberFieldFactorAlgEquiv F S T).symm.toAlgHom
  exact ⟨numberFieldSpreadAdelePointEquiv F S M X e
    (q.changeRing (numberFieldAdeleLevelOverι F S T).hom)⟩

end Langlands.Global

namespace Langlands.GroupScheme

open Langlands.Global

section Transporter

variable {S : Scheme.{u}} {G : GroupScheme S} (x : 𝟙_ (Over S) ⟶ G.X)

private theorem transporter_isPullback_left {W : Over S} (w : W ⟶ G.X) :
    IsPullback (pullback.fst w (G.conjugationOrbitMap x)).left
      (pullback.snd w (G.conjugationOrbitMap x)).left w.left (G.conjugationOrbitMap x).left :=
  (IsPullback.of_hasPullback w (G.conjugationOrbitMap x)).map (Over.forget S)

/-- For a separated group, the transporter to a section is closed in the group. -/
theorem isClosedImmersion_transporter_snd [IsSeparated G.X.hom] (y : 𝟙_ (Over S) ⟶ G.X) :
    IsClosedImmersion (pullback.snd y (G.conjugationOrbitMap x)).left := by
  have : IsClosedImmersion y.left := by
    have : IsClosedImmersion (y.left ≫ G.X.hom) := by
      rw [Over.w y]
      change IsClosedImmersion (𝟙 S)
      infer_instance
    exact IsClosedImmersion.of_comp y.left G.X.hom
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (transporter_isPullback_left x y) this

theorem isSeparated_transporter [IsSeparated G.X.hom] (y : 𝟙_ (Over S) ⟶ G.X) :
    IsSeparated (pullback y (G.conjugationOrbitMap x)).hom := by
  rw [← Over.w (pullback.snd y (G.conjugationOrbitMap x))]
  have := isClosedImmersion_transporter_snd x y
  infer_instance

theorem quasiCompact_transporter [IsSeparated G.X.hom] [QuasiCompact G.X.hom]
    (y : 𝟙_ (Over S) ⟶ G.X) :
    QuasiCompact (pullback y (G.conjugationOrbitMap x)).hom := by
  rw [← Over.w (pullback.snd y (G.conjugationOrbitMap x))]
  have := isClosedImmersion_transporter_snd x y
  infer_instance

/-- A property of the base change of the centralizer along a cover descends to the transporter
between two sections that become conjugate over that cover. -/
theorem transporter_property_of_cover {S' : Scheme.{u}} (b : S' ⟶ S)
    (P Q : MorphismProperty Scheme.{u}) [P.RespectsIso] [P.DescendsAlong Q] (hb : Q b)
    {T : GroupScheme S} {i : T ⟶ G} {y : 𝟙_ (Over S) ⟶ G.X}
    (hi : (G.pointCentralizer x).IsRepresentedBy i)
    (hconj : IsConjOnCover (Over.mk b) x y)
    (hP : P (pullback.fst b T.X.hom)) :
    P (pullback y (G.conjugationOrbitMap x)).hom := by
  obtain ⟨g, hg⟩ := hconj
  let U : Over S := Over.mk b
  let o := G.conjugationOrbitMap x
  have hg' : g⁻¹ * (toUnit U ≫ x) * g⁻¹⁻¹ = toUnit U ≫ y := by rw [hg, inv_inv]
  have hU : P (pullback.fst (toUnit U ≫ y) o).left := by
    rw [← transporterIso_hom_fst hi g⁻¹ hg', Over.comp_left]
    have : IsIso (transporterIso hi g⁻¹ hg').hom.left :=
      show IsIso ((Over.forget S).map (transporterIso hi g⁻¹ hg').hom) by infer_instance
    exact (MorphismProperty.cancel_left_of_respectsIso P _ _).mpr hP
  have hsq := (isPullback_pullback_comp (toUnit U) y o).map (Over.forget S)
  have hq : (toUnit U).left = b := by
    simp [U]
  have hfst : P (pullback.fst y o).left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := P) (Q := Q) hsq
      (by change Q (toUnit U).left; rw [hq]; exact hb) hU
  have : IsIso (𝟙_ (Over S)).hom := inferInstanceAs (IsIso (𝟙 S))
  rw [← Over.w (pullback.fst y o)]
  exact (MorphismProperty.cancel_right_of_respectsIso P _ _).mpr hfst

end Transporter

local notation "closureCover(" k ")" => Over.mk (algebraBaseMap k (AlgebraicClosure k))

/-- Two rational sections are adelically conjugate when their images are conjugate in the
points of the group over the adele ring. -/
def IsConjAdelic {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    (x y : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X) : Prop :=
  IsConj (α := ringTest F (Adeles F) ⟶ G.X) (toUnit _ ≫ x) (toUnit _ ≫ y)

/-- **Local conjugacy gives adelic conjugacy.** Let `x` and `y` be rational sections of a
separated quasi-compact group scheme over a number field which are conjugate over an algebraic
closure and over every completion. If the centralizer of `x` is represented by a smooth
geometrically connected group scheme, then `x` and `y` are conjugate by an adelic point. -/
theorem isConj_adeles_of_isConjAtEveryPlace {F : Type u} [Field F] [NumberField F]
    {G T : GroupScheme (Spec (CommRingCat.of F))} {i : T ⟶ G}
    {x y : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X}
    (hi : (G.pointCentralizer x).IsRepresentedBy i)
    [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [Smooth T.X.hom]
    [GeometricallyConnected T.X.hom]
    (hgeo : IsConjOnCover closureCover(F) x y) (hloc : IsConjAtEveryPlace (F := F) x y) :
    IsConjAdelic x y := by
  classical
  unfold IsConjAdelic
  let o := G.conjugationOrbitMap x
  let Tr := pullback y o
  have : IsSeparated Tr.hom := isSeparated_transporter x y
  have : QuasiCompact Tr.hom := quasiCompact_transporter x y
  obtain ⟨h₁, h₂, h₃⟩ := fieldExtension_fpqc F (AlgebraicClosure F)
  have : Smooth Tr.hom :=
    transporter_property_of_cover x (algebraBaseMap F (AlgebraicClosure F)) @Smooth
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) ⟨⟨h₁, h₂⟩, h₃⟩ hi hgeo inferInstance
  have : GeometricallyConnected Tr.hom := by
    have : MorphismProperty.DescendsAlong
        (@GeometricallyConnected : MorphismProperty Scheme.{u}) @Surjective :=
      GeometricallyConnected.descendsAlong_surjective
    have : MorphismProperty.RespectsIso @GeometricallyConnected.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    exact transporter_property_of_cover x _ @GeometricallyConnected @Surjective h₁ hi hgeo
      inferInstance
  have hlocal : ∀ v : Place F, Nonempty (RingPoint F Tr (placeCompletion F v)) := by
    intro v
    obtain ⟨h, hh⟩ := isConj_iff.mp (hloc v)
    exact ⟨pullback.lift (toUnit _) h (by rw [comp_conjugationOrbitMap G x h, hh]; rfl)⟩
  obtain ⟨p⟩ := nonempty_numberFieldAdelePoints_of_local F Tr hlocal
  refine isConj_iff.mpr ⟨p ≫ pullback.snd y o, ?_⟩
  calc _ = (p ≫ pullback.snd y o) ≫ o := (comp_conjugationOrbitMap G x _).symm
    _ = (p ≫ pullback.fst y o) ≫ y := by simp only [Category.assoc, pullback.condition, o]
    _ = _ := by rw [toUnit_unique (p ≫ pullback.fst y o) (toUnit _)]

/-- **Adelic conjugacy gives local conjugacy.** Projecting an adelic conjugator to each
completion conjugates the images of two rational sections there. -/
theorem isConjAtEveryPlace_of_isConj_adeles {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    {x y : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X}
    (h : IsConjAdelic x y) :
    IsConjAtEveryPlace (F := F) x y := by
  intro v
  unfold IsConjAdelic at h
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  let φ : ringTest F (placeCompletion F v) ⟶ ringTest F (Adeles F) :=
    ringTestMap F (adeleProjection (F := F) v)
  have hφ := congrArg (fun p => φ ≫ p) hg
  simp only [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, comp_toUnit] at hφ
  exact isConj_iff.mpr ⟨φ ≫ g, hφ⟩

/-- For two rational sections conjugate over an algebraic closure, whose first centralizer is
represented by a smooth geometrically connected group scheme in a separated quasi-compact group,
conjugacy by an adelic point is equivalent to conjugacy over every completion. -/
theorem isConj_adeles_iff_isConjAtEveryPlace {F : Type u} [Field F] [NumberField F]
    {G T : GroupScheme (Spec (CommRingCat.of F))} {i : T ⟶ G}
    {x y : 𝟙_ (Over (Spec (CommRingCat.of F))) ⟶ G.X}
    (hi : (G.pointCentralizer x).IsRepresentedBy i)
    [IsSeparated G.X.hom] [QuasiCompact G.X.hom] [Smooth T.X.hom]
    [GeometricallyConnected T.X.hom]
    (hgeo : IsConjOnCover closureCover(F) x y) :
    IsConjAdelic x y ↔ IsConjAtEveryPlace (F := F) x y :=
  ⟨isConjAtEveryPlace_of_isConj_adeles, isConj_adeles_of_isConjAtEveryPlace hi hgeo⟩

end Langlands.GroupScheme
