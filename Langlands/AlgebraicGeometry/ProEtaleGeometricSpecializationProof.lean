import Langlands.AlgebraicGeometry.ProEtaleGeometricSpecialization
import Langlands.Galois.Local.SeparableHenselian
import Langlands.Galois.Local.SpectralProof
import WeilConjectures.AlgebraicGeometry.Sites.StrictlyHenselianWeaklyEtale
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! # Realizing geometric specialization by a strictly henselian valuation ring -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation

namespace Langlands.AlgebraicGeometry

namespace ProEtaleSpecialization

section Local

variable {R : Type u} [CommRing R] [IsStrictlyHenselianLocalRing R]
  {k : Type u} [Field k] {X Y : Scheme.{u}}
  (c : Spec (.of k) ⟶ Spec (.of R)) (hc : c (closedPoint k) = closedPoint R)
include hc

/-- A lift at the closed point extends over the strictly henselian base. -/
theorem extend (p : Y ⟶ X) [WeaklyEtale p] (a : Spec (.of R) ⟶ X)
    (x : Spec (.of k) ⟶ Y) (hx : x ≫ p = c ≫ a) :
    ∃ l : Spec (.of R) ⟶ Y, l ≫ p = a ∧ c ≫ l = x := by
  obtain ⟨s, hs, hcs⟩ := Scheme.exists_section_comp_eq_of_weaklyEtale
    (pullback.snd p a) c hc (pullback.lift x c hx) (pullback.lift_snd _ _ _)
  refine ⟨s ≫ pullback.fst p a, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  · rw [← Category.assoc, hcs, pullback.lift_fst]

/-- Uniqueness follows by extending the common point through the diagonal. -/
theorem extend_unique (p : Y ⟶ X) [WeaklyEtale p] {l m : Spec (.of R) ⟶ Y}
    (h : l ≫ p = m ≫ p) (h' : c ≫ l = c ≫ m) : l = m := by
  have hdiag : (c ≫ l) ≫ pullback.diagonal p = c ≫ pullback.lift l m h := by
    apply pullback.hom_ext
    · simp
    · simp [h']
  obtain ⟨u, hu, -⟩ := extend c hc (pullback.diagonal p) _ _ hdiag
  have h₁ := congrArg (· ≫ pullback.fst p p) hu
  have h₂ := congrArg (· ≫ pullback.snd p p) hu
  simp only [Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
    Category.comp_id, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  exact h₁.symm.trans h₂

/-- Extend each lift over the local base and restrict along `g`. Uniqueness of
the extension makes these restrictions natural in the weakly étale object. -/
private theorem local_specialization {K L : Type u} [Field K] [Field L]
    [IsAlgClosed K] [IsAlgClosed L] (s : Spec (.of K) ⟶ X) (t : Spec (.of L) ⟶ X)
    (a : Spec (.of R) ⟶ X) (g : Spec (.of K) ⟶ Spec (.of R)) (hg : g ≫ a = s)
    (e : Spec (.of k) ⟶ Spec (.of L)) (he : e ≫ t = c ≫ a) :
    ∃ f : geometricProEtalePoint s ⟶ geometricProEtalePoint t,
      ∀ (U : X.ProEt) (x : Over.mk t ⟶ (Scheme.ProEt.forget X).obj U),
        let y := (f.hom.app U ⟨x⟩).down
        y.left (closedPoint K) ⤳ x.left (closedPoint L) := by
  have lifts (U : X.ProEt) (x : Over.mk t ⟶ (Scheme.ProEt.forget X).obj U) :
      ∃ l : Spec (.of R) ⟶ U.left, l ≫ U.hom = a ∧ c ≫ l = e ≫ x.left := by
    apply extend c hc U.hom a
    exact (Category.assoc e x.left U.hom).trans ((congrArg (e ≫ ·) (Over.w x)).trans he)
  choose l hl hcl using lifts
  let y (U : X.ProEt) (x : Over.mk t ⟶ (Scheme.ProEt.forget X).obj U) :
      Over.mk s ⟶ (Scheme.ProEt.forget X).obj U :=
    Over.homMk (g ≫ l U x) (by
      change (g ≫ l U x) ≫ U.hom = s
      rw [Category.assoc, hl, hg])
  refine ⟨⟨⟨fun U => ↾fun z => ULift.up (y U z.down), ?_⟩⟩, ?_⟩
  · intro U V f
    apply ConcreteCategory.hom_ext
    rintro ⟨x⟩
    let x' := x ≫ (Scheme.ProEt.forget X).map f
    have hn : l V x' = l U x ≫ f.left := by
      apply extend_unique c hc V.hom
      · have hf : f.left ≫ V.hom = U.hom := MorphismProperty.Over.w f
        rw [Category.assoc, hf, hl, hl]
      · rw [hcl, ← Category.assoc, hcl]
        exact (Category.assoc e x.left f.left).symm
    apply ULift.ext
    apply Over.OverMorphism.ext
    change g ≫ l V x' = (g ≫ l U x) ≫ f.left
    rw [hn, Category.assoc]
  · intro U x
    change (g ≫ l U x) (closedPoint K) ⤳ x.left (closedPoint L)
    have hs := (specializes_closedPoint (g (closedPoint K))).map (l U x).continuous
    have hx : l U x (closedPoint R) = x.left (closedPoint L) := by
      rw [← hc]
      exact (congrArg (fun p : Spec (.of k) ⟶ U.left => p (closedPoint k)) (hcl U x)).trans
        (congrArg (fun z => x.left z) (Subsingleton.elim (e (closedPoint k)) (closedPoint L)))
    exact hs.trans (specializes_of_eq hx)

end Local

/-- A geometric point over `t` factors through the chosen algebraic closure point. -/
private theorem through_geometricPoint {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (z : Spec (.of k) ⟶ X) (t : X) (ht : z (closedPoint k) = t) :
    ∃ e : Spec (.of k) ⟶ Spec (.of (AlgebraicClosure (X.residueField t))),
      e ≫ geometricPoint X t = z := by
  subst t
  let F := X.residueField (z (closedPoint k))
  let ι : F ⟶ CommRingCat.of k := Scheme.descResidueField (Scheme.stalkClosedPointTo z)
  let _ := ι.hom.toAlgebra
  let j : AlgebraicClosure F →ₐ[F] k := IsAlgClosed.lift
  refine ⟨Spec.map (CommRingCat.ofHom j.toRingHom), ?_⟩
  have hj : CommRingCat.ofHom (algebraMap F (AlgebraicClosure F)) ≫
      CommRingCat.ofHom j.toRingHom = ι := by
    ext x
    exact j.commutes x
  unfold geometricPoint
  rw [← Spec.map_comp_assoc, hj]
  exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k X z

end ProEtaleSpecialization

open ProEtaleSpecialization

/-- Realize a specialization on every weakly étale neighbourhood using a single
valuation subring of the algebraic closure of the general residue field. -/
theorem proEtaleGeometricSpecialization : ProEtaleGeometricSpecializationStatement.{u} := by
  intro X s t h
  let K := AlgebraicClosure (X.residueField s)
  let ι : X.residueField s ⟶ CommRingCat.of K :=
    CommRingCat.ofHom (algebraMap (X.residueField s) K)
  let φ : X.presheaf.stalk t ⟶ CommRingCat.of K :=
    X.presheaf.stalkSpecializes h ≫ X.residue s ≫ ι
  obtain ⟨A, hA, hlocal⟩ := exists_factor_valuationRing φ.hom
  let ψ : X.presheaf.stalk t ⟶ CommRingCat.of A :=
    CommRingCat.ofHom (φ.hom.codRestrict A.toSubring hA)
  let a := Spec.map ψ ≫ X.fromSpecStalk t
  let g := Spec.map (CommRingCat.ofHom (algebraMap A K))
  have hg : g ≫ a = geometricPoint X s := by
    dsimp only [g, a, geometricPoint, Scheme.fromSpecResidueField]
    rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk h]
    simp_rw [← Spec.map_comp_assoc]
    rfl
  have hat : a (closedPoint A) = t := by
    have hψ : Spec.map ψ (closedPoint A) = closedPoint (X.presheaf.stalk t) :=
      comap_closedPoint (S := A) (φ.hom.codRestrict A.toSubring hA)
    exact (congrArg (fun z => X.fromSpecStalk t z) hψ).trans X.fromSpecStalk_closedPoint
  let _ : HenselianLocalRing A := LocalGalois.Separable.sepClosed_henselian A
  let _ : IsAlgClosed (ResidueField A) := LocalGalois.residue_isAlgClosed A
  let _ : IsStrictlyHenselianLocalRing A := ⟨inferInstance⟩
  let c := Spec.map (CommRingCat.ofHom (residue A))
  have hc : c (closedPoint (ResidueField A)) = closedPoint A := comap_closedPoint (residue A)
  obtain ⟨e, he⟩ := through_geometricPoint (c ≫ a) t ((congrArg (fun z => a z) hc).trans hat)
  exact local_specialization c hc _ _ a g hg e he

end Langlands.AlgebraicGeometry
