import Langlands.GroupScheme.Loop.SmoothQuotient
import Langlands.AlgebraicGeometry.IndSchemeQuotientProof
import Langlands.AlgebraicGeometry.PointTopology.AdicSmoothPointLifting
import Langlands.GroupScheme.Loop.CosetComparisonProof

/-! # Lifting framed torsors over smooth covers of the coefficient scheme -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.GroupScheme.Loop

open IndSchemePresentation

namespace DiscSections

/-- The section of the disc at parameter zero. -/
def zero (A : Type u) [CommRing A] :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (PowerSeries A)) :=
  Spec.map (CommRingCat.ofHom PowerSeries.constantCoeff)

private theorem lift (A : Type u) [CommRing A]
    (X : Over (Spec (CommRingCat.of (PowerSeries A)))) [Smooth X.hom] [IsAffineHom X.hom]
    (x : Spec (CommRingCat.of A) ⟶ X.left) (hx : x ≫ X.hom = zero A) :
    Nonempty (Over.mk (𝟙 (Spec (CommRingCat.of (PowerSeries A)))) ⟶ X) := by
  let I := Ideal.span ({PowerSeries.X} : Set (PowerSeries A))
  have : IsAdicComplete I (PowerSeries A) := by unfold I; infer_instance
  have : IsAffine X.left := isAffine_of_isAffineHom X.hom
  let c : CommRingCat.of A ⟶ CommRingCat.of (PowerSeries A ⧸ I) :=
    CommRingCat.ofHom ((Ideal.Quotient.mk I).comp PowerSeries.C)
  have hc : Spec.map c ≫ zero A = Spec.algebraMap (PowerSeries A) (PowerSeries A ⧸ I) := by
    unfold zero Spec.algebraMap
    rw [← Spec.map_comp]
    congr 1
    ext a
    change Ideal.Quotient.mk I (PowerSeries.C (PowerSeries.constantCoeff a)) = Ideal.Quotient.mk I a
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub,
      PowerSeries.constantCoeff_C, sub_self]
  have h : Nonempty (RingPoint (PowerSeries A) X (PowerSeries A ⧸ I)) := by
    refine ⟨Over.homMk (Spec.map c ≫ x) ?_⟩
    change (Spec.map c ≫ x) ≫ X.hom = Spec.algebraMap (PowerSeries A) (PowerSeries A ⧸ I)
    rw [Category.assoc, hx]
    exact hc
  obtain ⟨p⟩ := nonempty_ringPoint_of_quotient (PowerSeries A) X I h
  exact ⟨(ringTestSelfIso (PowerSeries A)).inv ≫ p⟩

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}

private theorem natural (f : A ⟶ B) :
    zero B ≫ (discSpecMap f).left = ((algSpec k).map f.op).left ≫ zero A := by
  change zero B ≫ Spec.map (CommRingCat.ofHom (PowerSeries.map f.hom.toRingHom)) =
    Spec.map (CommRingCat.ofHom f.hom.toRingHom) ≫ zero A
  unfold zero
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem cover (X : Over (discSpec A).left) [Smooth X.hom] [IsAffineHom X.hom]
    [Surjective X.hom] :
    ∃ (B : CommAlgCat.{u} k) (f : A ⟶ B),
      Smooth ((algSpec k).map f.op).left ∧ Surjective ((algSpec k).map f.op).left ∧
      ∃ y : Spec (CommRingCat.of B) ⟶ X.left, y ≫ X.hom = ((algSpec k).map f.op).left ≫ zero A := by
  let Z := pullback X.hom (zero A)
  let q : Z ⟶ Spec (CommRingCat.of A) := pullback.snd X.hom (zero A)
  let T : Over (Spec k) := Over.mk (q ≫ ((algSpec k).obj (op A)).hom)
  have h : (algSpec k).essImage T := by
    apply essImage_algSpec.mpr
    have : IsAffineHom (pullback.snd X.hom (zero A)) :=
      MorphismProperty.pullback_snd _ _ (inferInstance : IsAffineHom X.hom)
    exact isAffine_of_isAffineHom (pullback.snd X.hom (zero A))
  let B := h.witness.unop
  let e : (algSpec k).obj (op B) ≅ T := h.getIso
  have : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  let j : (algSpec k).obj (op B) ⟶ (algSpec k).obj (op A) := e.hom ≫ Over.homMk q rfl
  let f : A ⟶ B := (algSpec.fullyFaithful.preimage j).unop
  have hf : (algSpec k).map f.op = j := algSpec.fullyFaithful.map_preimage j
  refine ⟨B, f, ?_⟩
  rw [hf]
  change Smooth (e.hom.left ≫ pullback.snd X.hom (zero A)) ∧
    Surjective (e.hom.left ≫ pullback.snd X.hom (zero A)) ∧ _
  refine ⟨inferInstance, inferInstance, e.hom.left ≫ pullback.fst X.hom (zero A), ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem localSections (X : Over (discSpec A).left) [Smooth X.hom] [IsAffineHom X.hom]
    [Surjective X.hom] :
    ∃ (B : CommAlgCat.{u} k) (f : A ⟶ B),
      Smooth ((algSpec k).map f.op).left ∧ Surjective ((algSpec k).map f.op).left ∧
      Nonempty (Over.mk (𝟙 (discSpec B).left) ⟶ (Over.pullback (discSpecMap f).left).obj X) := by
  obtain ⟨B, f, hsm, hs, y, hy⟩ := cover X
  refine ⟨B, f, hsm, hs, ?_⟩
  let b := (discSpecMap f).left
  have : Smooth ((Over.pullback b).obj X).hom := inferInstanceAs (Smooth (pullback.snd X.hom b))
  have : IsAffineHom ((Over.pullback b).obj X).hom :=
    show IsAffineHom (pullback.snd X.hom b) from
      MorphismProperty.pullback_snd _ _ (inferInstance : IsAffineHom X.hom)
  exact lift B ((Over.pullback b).obj X) (pullback.lift y (zero B) (hy.trans (natural f).symm))
    (pullback.lift_snd _ _ _)

end DiscSections

set_option backward.isDefEq.respectTransparency false in
theorem localLoopRepresentatives : LocalLoopRepresentativesStatement.{u} := by
  intro k G hsm haf A z
  induction z using Quotient.inductionOn with
  | _ x =>
    have : Smooth (discGroup G A).X.hom :=
      inferInstanceAs (Smooth (pullback.snd G.X.hom (discSpec A).hom))
    have : IsAffineHom (discGroup G A).X.hom :=
      show IsAffineHom (pullback.snd G.X.hom (discSpec A).hom) from
        MorphismProperty.pullback_snd _ _ haf
    have : IsAffineHom x.P.X.hom := x.P.affine
    have : Smooth x.P.X.hom := IntegralTorsorPoint.smooth_of_isIso_leftSMul (discGroup G A)
      x.P.X x.P.flat x.P.surjective inferInstance x.P.isIso_leftSMul
    have : Surjective x.P.X.hom := x.P.surjective
    obtain ⟨B, f, hsm', hs, hp⟩ := DiscSections.localSections x.P.X
    exact ⟨B, f, hsm', hs, ((cosetImage G B).2 (x.map f)).mpr hp⟩

theorem smoothQuotient : SmoothQuotientStatement.{u} := by
  refine ⟨localLoopRepresentatives, ?_⟩
  intro K _ _ H G _ _ _ i p hp hi
  have hl : HasSmoothLocalLifts p := by
    intro A x
    obtain ⟨B, f, hsm, hs, c, hc⟩ := localLoopRepresentatives G A x
    refine ⟨B, f, hsm, hs, ?_⟩
    induction c using Quotient.inductionOn with
    | _ g =>
      obtain ⟨y, hy⟩ := (bijective_loops i hi B).surjective g
      exact ⟨_, (hp B y).trans ((congrArg
        (fun z => Quotient.mk _ (ofLoop G (A := B) z)) hy).trans hc)⟩
  exact ⟨hl, fun P Q => geometricQuotient P Q p hl⟩

end Langlands.GroupScheme.Loop
