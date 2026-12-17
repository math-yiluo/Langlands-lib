import Langlands.Ngo.Hitchin.CocharacterInterpolation
import Langlands.Ngo.Hitchin.CocharacterModification
import Langlands.Ngo.Hitchin.MarkedModificationBaseChangeProof
import Langlands.Ngo.Hitchin.PointedModificationSquareProof
import Langlands.Ngo.Hitchin.RegularTorusChartProof

/-! # Interpolation on a framed modification square -/

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

universe u v w

namespace Langlands.Ngo.Hitchin

section

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {T C : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {P : Over X.left} {J : CommGroupScheme C.left}
  {a : Parameter X C A} {x : A ⟶ X} {b : A.left ⟶ T.left} {w : A.left ⟶ P.left}
  {I : Type v} {M : Type w} [AddCommGroup M] {N : Type u} [AddCommGroup N]
  (D : FramedModification X rs π P a x b w)
  (R : RootDatum I M N) (H : RegularTorusChart rs π P J M)

/-- Evaluate all cocharacters at the overlap unit in the chosen frame. -/
theorem FramedModification.exists_transitions :
    ∃ g : N → (D.Q.K ⟶ (centralizer X J a).X),
      ∀ ν, HasCocharacterValues X a x b w R H D ν (g ν) := by
  let ev := H.chart X a D.Q.K (D.E.restrict ((Over.map a.left).map D.Q.j))
  exact ⟨cocharacterTransition (G := (centralizer X J a).toGrp) R ev D.D.u,
    fun ν => eval_cocharacterTransition (G := (centralizer X J a).toGrp) R ev D.D.u ν⟩

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Restricting a frame to the overlap commutes with changing the parameter. -/
private theorem restrict_testPieceMap (U : Over A.left) :
    (D.E.restrict (testPieceMap X a D.Q.D U)).restrict
        ((Over.map (testParameter X a U).left).map
          ((Over.pullback (testCurveMap X a U).left).map D.Q.j)) =
      (D.E.restrict ((Over.map a.left).map D.Q.j)).restrict (testPieceMap X a D.Q.K U) := by
  simp [RegularTorusFrame.restrict, testPieceMap]

/-- A single framed square and its transitions specialize together to any test,
and the modification condition agrees with `IsTestModification`. -/
theorem FramedModification.exists_test [IsSeparated X.hom]
    (U : Over A.left) (g : N → (D.Q.K ⟶ (centralizer X J a).X))
    (hg : ∀ ν, HasCocharacterValues X a x b w R H D ν (g ν)) :
    ∃ (D' : FramedModification X rs π P (testParameter X a U) (testProjection A U ≫ x)
        (U.hom ≫ b) (U.hom ≫ w)) (g' : N → (D'.Q.K ⟶ (testCentralizer X J a U).X)),
      (∀ ν, HasCocharacterValues X (testParameter X a U) (testProjection A U ≫ x)
        (U.hom ≫ b) (U.hom ≫ w) R H D' ν (g' ν)) ∧
      ∀ ν (F : picardTest X J a U), IsTestModification X J a D.Q (g ν) U F ↔
        FppfTorsor.IsModification D'.Q.i D'.Q.j (g' ν) F := by
  obtain ⟨hz, sq, hev⟩ := regularTorusChart B X A T C rs π P J a x U
  obtain ⟨h, L, hd, -, hu⟩ := markedModificationBaseChange sq D.Q D.D
  let f := (testCurveMap X a U).left
  let D' : FramedModification X rs π P (testParameter X a U) (testProjection A U ≫ x)
      (U.hom ≫ b) (U.hom ≫ w) := {
    Q := D.Q.baseChange f h
    D := L
    E := D.E.restrict (testPieceMap X a D.Q.D U)
    toral := by
      change L.d ≫ Limits.pullback.fst D.Q.D.hom f ≫ D.E.b = _
      rw [← Category.assoc, hd, Category.assoc, D.toral]
    outer := by
      change L.d ≫ Limits.pullback.fst D.Q.D.hom f ≫ D.E.w = _
      rw [← Category.assoc, hd, Category.assoc, D.outer] }
  refine ⟨D', fun ν => testTransition X J a (g ν) U, ?_, fun _ _ => Iff.rfl⟩
  intro ν χ
  change H.chart X (testParameter X a U) ((Over.pullback f).obj D.Q.K)
    ((D.E.restrict (testPieceMap X a D.Q.D U)).restrict
      ((Over.map (testParameter X a U).left).map ((Over.pullback f).map D.Q.j)))
    (testTransition X J a (g ν) U) (Multiplicative.ofAdd χ) = L.u ^ (R.toPerfPair χ ν)
  rw [restrict_testPieceMap, hev M H, hg ν χ, map_zpow, hu]

end

/-- The fixed mark admits a square with the specified toral and outer lifts. -/
theorem pointedFramedModification (k : Type u) [Field k] (X : Over (Spec (CommRingCat.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
    (A : Over (Spec (CommRingCat.of k))) (T C : Over X.left)
    (π : T ⟶ C) (rs : C.left.Opens) [Etale (π.left ∣_ rs)]
    (P : Over X.left) [Etale P.hom] (a : Parameter X C A)
    (x : Over.mk (𝟙 _) ⟶ X) (r : Spec (CommRingCat.of k) ⟶ P.left) (hr : r ≫ P.hom = x.left) :
    let S := pointedSpace X rs a π x
    Nonempty (FramedModification X rs π P (pointedParameter X rs a π x) (fixedMark X x S)
      (pointedToralLift X rs a π x) (S.hom ≫ r)) := by
  intro S
  let c := pointedParameter X rs a π x
  obtain ⟨Q, D, t, s, ht, hreg, hs, hdt, hds⟩ :=
    pointedModificationSquare k X A T C π rs P a x r hr
  let E : RegularTorusFrame rs π P ((Over.map c.left).obj Q.D) := {
    b := t
    w := s
    toral := ht
    regular := by
      rw [ht] at hreg
      exact hreg
    outer := by
      change s ≫ P.hom = (Q.D.hom ≫ c.left) ≫ C.hom
      rw [Category.assoc, Over.w, hs] }
  exact ⟨Q, D, E, hdt, hds⟩

/-- The cocharacter transitions on the pointed family realize the prescribed
geometric maps on every geometric curve. -/
theorem cocharacterInterpolation : CocharacterInterpolationStatement.{u,v,w} := by
  intro k _ X _ _ A T C π rs _ P _ a x r hr S c z b w J _ I M _ N _ R H h q hq
  obtain ⟨D⟩ := pointedFramedModification k X A T C π rs P a x r hr
  obtain ⟨g, hg⟩ := D.exists_transitions R H
  refine ⟨D, g, hg, ?_⟩
  intro ν p F hF
  obtain ⟨D', g', hg', hmod⟩ :=
    D.exists_test R H (Over.mk p.s) g hg
  exact hq p D' ν (g' ν) F (hg' ν) ((hmod ν F).mp hF)

end Langlands.Ngo.Hitchin
