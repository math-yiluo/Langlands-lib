import Langlands.Ngo.Local.AuxiliaryGroupSequence
import Langlands.Ngo.Local.AuxiliaryRootSequenceProof
import Langlands.GroupScheme.AffineTorusQuotientProof

/-! # Base change of the auxiliary sequence and its character formulas -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open Langlands.Ngo.Cameral Multiplicative

universe u v

namespace AuxiliaryGroup

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

private theorem transport {R : CommRingCat.{u}} [Nontrivial R] {Q X : Type u}
    [AddCommGroup Q] [AddCommGroup X] (r : Q →+ X) (hr : Function.Injective r)
    (H G : GroupScheme (Spec R)) [IsAffine H.X.left] [IsAffine G.X.left] [Smooth H.X.hom]
    {F F₁ : CommAlgCat.{u} R ⥤ GrpCat.{u}}
    (e : H.affinePointFunctor ≅ F) (d : G.affinePointFunctor ≅ F₁)
    (i : F ⟶ F₁) (p : F₁ ⟶ Diagonalizable.functor R Q) (s : Diagonalizable.functor R X ⟶ F₁)
    (hi : ∀ A, Function.Injective (i.app A))
    (he : ∀ A b, p.app A b = 1 ↔ ∃ a, i.app A a = b)
    (hsp : s ≫ p = Diagonalizable.restrict R r) :
    ∃ (j : H ⟶ G) (q : G ⟶ (Diagonalizable.groupScheme R Q).toGrp),
      Mono j.hom.hom ∧ Smooth q.hom.hom.left ∧ Surjective q.hom.hom.left ∧
      (∀ (T : Over (Spec R)) (g : T ⟶ G.X),
        g ≫ q.hom.hom = 1 ↔ g ∈ (SubgroupFunctor.range j).carrier T) ∧
      PointSquare j e d i ∧
      ∀ A (b : G.affinePoints A),
        Corepresented.affinePointsEquiv _ (Diagonalizable.grpCorepresentation R Q) A
          (b ≫ q.hom.hom) = p.app A (d.hom.app A b) := by
  have hd (A) (b : F₁.obj A) : d.hom.app A (d.inv.app A b) = b :=
    ConcreteCategory.congr_hom (d.inv_hom_id_app A) b
  have hdi (A) (b : G.affinePointFunctor.obj A) : d.inv.app A (d.hom.app A b) = b :=
    ConcreteCategory.congr_hom (d.hom_inv_id_app A) b
  have hei (A) (a : F.obj A) : e.hom.app A (e.inv.app A a) = a :=
    ConcreteCategory.congr_hom (e.inv_hom_id_app A) a
  obtain ⟨j, q, _, hm, hsm, hsurj, hall, _, hj, hq, _⟩ :=
    affineTorusQuotient R Q X r hr H G (e.hom ≫ i ≫ d.inv) (d.hom ≫ p) (s ≫ d.inv)
      (fun A => (ConcreteCategory.bijective_of_isIso (d.inv.app A)).1.comp
        ((hi A).comp (ConcreteCategory.bijective_of_isIso (e.hom.app A)).1)) (by
        intro A b
        refine (he A (d.hom.app A b)).trans ?_
        constructor
        · rintro ⟨a, ha⟩
          refine ⟨e.inv.app A a, ?_⟩
          change d.inv.app A (i.app A (e.hom.app A (e.inv.app A a))) = b
          rw [hei, ha, hdi]
        · rintro ⟨a, rfl⟩
          exact ⟨e.hom.app A a, (hd A _).symm⟩) (by rw [Category.assoc, d.inv_hom_id_assoc, hsp])
  refine ⟨j, q, hm, hsm, hsurj, hall, ?_, hq⟩
  intro A x
  exact (congrArg (d.hom.app A) (hj A x)).trans (hd A _)

private theorem split (R : CommRingCat.{u}) (D : BasedDatum.{v,u,u}) :
    IsSplitTorus (Diagonalizable.groupScheme R (Q D)).toGrp := by
  classical
  exact Diagonalizable.isSplitTorus R (Module.Free.chooseBasis ℤ (Q D)).equivFun.toAddEquiv

private theorem affine {K : Type u} [Field K] {I : Type v} {M N : Type u}
    [AddCommGroup M] [AddCommGroup N] {P : RootDatum I M N}
    (a : toralInvariants K P →ₐ[K] PowerSeries K)
    (J : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K P))))
    [IsAffine J.toGrp.X.left] :
    IsAffine (arcGroup a J).toGrp.X.left := by
  let _ := a.toRingHom.toAlgebra
  change IsAffine (Limits.pullback J.toGrp.X.hom
    (Spec.algebraMap (toralInvariants K P) (PowerSeries K)))
  infer_instance

end AuxiliaryGroup

set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

private theorem realize {K : Type u} [Field K] (D : BasedDatum.{v,u,u})
    (hg : GoodCharacteristic K D.base)
    (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
    (H G : GroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsAffine H.X.left] [IsAffine G.X.left] [Smooth H.X.hom]
    (E : H.affinePointFunctor ≅ arcTest a ⋙ rootFunctor K D.datum)
    (E₁ : G.affinePointFunctor ≅ arcTest a ⋙ auxiliaryTest K D ⋙ rootFunctor K (datum D)) :
    let R := CommRingCat.of (PowerSeries K)
    let C := (Diagonalizable.groupScheme R (Q D)).toGrp
    ∃ (j : H ⟶ G) (p : G ⟶ C),
      Mono j.hom.hom ∧ IsSplitTorus C ∧ Smooth p.hom.hom.left ∧ Surjective p.hom.hom.left ∧
      (∀ (T : Over (Spec R)) (g : T ⟶ G.X),
        g ≫ p.hom.hom = 1 ↔ g ∈ (SubgroupFunctor.range j).carrier T) ∧
      ∀ A : CommAlgCat.{u} R,
      let B := (arcTest a).obj A
      let B₁ := (auxiliaryTest K D).obj B
      ∃ c : coverRing K (datum D) B₁ ≃+* coverRing K D.datum B,
        (∀ (f : toralAlgebra K (X D)) (z : B₁),
          c (f ⊗ₜ[toralInvariants K (datum D)] z) =
            toralMap K (Endoscopy.ConnectedCentreDatum.restrict D) f ⊗ₜ[toralInvariants K D.datum]
              (show B from z)) ∧
        (∀ (x : affinePoints H A) (m : X D),
          let y : rootPoints K D.datum B := E.hom.app A x
          let y₁ : rootPoints K (datum D) B₁ :=
            E₁.hom.app A (x ≫ j.hom.hom)
          c (y₁.val.val (ofAdd m) : coverRing K (datum D) B₁) =
            (y.val.val (ofAdd (Endoscopy.ConnectedCentreDatum.restrict D m)) :
              coverRing K D.datum B)) ∧
        (∀ (x : affinePoints G A) (q : Q D),
          let y₁ : rootPoints K (datum D) B₁ :=
            E₁.hom.app A x
          let χ : Multiplicative (Q D) →* Bˣ :=
            Corepresented.affinePointsEquiv _ (Diagonalizable.grpCorepresentation R (Q D)) A
              (x ≫ p.hom.hom)
          c (y₁.val.val (ofAdd (quotientChars D q)) : coverRing K (datum D) B₁) =
            (1 : toralAlgebra K D.X) ⊗ₜ[toralInvariants K D.datum] (χ (ofAdd q) : B)) := by
  intro R C
  let I := Functor.whiskerLeft (arcTest a) (AuxiliaryRoot.inclusion D hg)
  let P : (arcTest a ⋙ auxiliaryTest K D ⋙ rootFunctor K (datum D)) ⟶
      Diagonalizable.functor R (Q D) := Functor.whiskerLeft (arcTest a) (AuxiliaryRoot.projection D hg)
  let S : Diagonalizable.functor R D.X ⟶
      (arcTest a ⋙ auxiliaryTest K D ⋙ rootFunctor K (datum D)) :=
    Functor.whiskerLeft (arcTest a) (AuxiliaryRoot.sectionMap D hg)
  let r : Q D →+ D.X := (Q D).subtype.toAddMonoidHom
  have data :=
    AuxiliaryGroup.transport r Subtype.val_injective H G E E₁ I P S
      (fun A => AuxiliaryRoot.inc_injective D hg ((arcTest a).obj A))
      (fun A => AuxiliaryRoot.proj_exact D hg ((arcTest a).obj A)) (by
        apply NatTrans.ext
        funext A
        apply GrpCat.ext
        intro χ
        change (show Multiplicative (Q D) →* Aˣ from P.app A (S.app A χ)) =
          (show Multiplicative (Q D) →* Aˣ from (Diagonalizable.restrict R r).app A χ)
        apply MonoidHom.ext
        intro m
        exact AuxiliaryRoot.proj_torusLift D hg ((arcTest a).obj A) χ m.toAdd)
  refine Exists.elim data fun j hj' => Exists.elim hj' fun q h => ?_
  have hj := h.2.2.2.2.1
  have hq := h.2.2.2.2.2
  refine ⟨j, q, h.1, AuxiliaryGroup.split R D, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  intro A B B₁
  let c := AuxiliaryRoot.cover D hg B
  refine ⟨c, AuxiliaryRoot.cover_tmul D hg B, ?_, ?_⟩
  · intro x m
    have he' : E₁.hom.app A (x ≫ j.hom.hom) = I.app A (E.hom.app A x) := hj A x
    refine (congrArg (fun y : rootPoints K (datum D) B₁ =>
      c (y.val.val (ofAdd m) : coverRing K (datum D) B₁)) he').trans ?_
    exact congrArg Units.val (AuxiliaryRoot.inc_spec D hg B (E.hom.app A x) m)
  · intro x m
    refine (congrArg Units.val (AuxiliaryRoot.proj_spec D hg B (E₁.hom.app A x) m).symm).trans ?_
    exact congrArg (fun χ : Multiplicative (Q D) →* Bˣ =>
      (1 : toralAlgebra K D.X) ⊗ₜ[toralInvariants K D.datum] (χ (ofAdd m) : B))
      (hq A x).symm

theorem auxiliaryGroupSequence : AuxiliaryGroupSequenceStatement.{u,v} := by
  intro K _ D hg α hα
  have he : α = auxiliaryBase K D := AlgHom.ext fun f => Subtype.ext (hα f)
  subst α
  intro a J J₁ _ _ _ _ e e₁ R H G C
  have : IsAffine H.X.left := AuxiliaryGroup.affine a J
  have : IsAffine G.X.left := AuxiliaryGroup.affine (a.comp (auxiliaryBase K D)) J₁
  have : Smooth H.X.hom := by
    let _ := a.toRingHom.toAlgebra
    change Smooth (Limits.pullback.snd J.toGrp.X.hom
      (Spec.algebraMap (toralInvariants K D.datum) (PowerSeries K)))
    infer_instance
  exact realize D hg a H G (arcRootIso (M := J) a e)
    (arcRootIso (M := J₁) (a.comp (auxiliaryBase K D)) e₁)

end Langlands.Ngo.Local
