import Langlands.Ngo.Counting.QuotientTwists
import Langlands.Ngo.Counting.SchemeCocycleProof
import Langlands.Ngo.Counting.TorsorDescentProof
import Langlands.Ngo.Counting.TorsorRealizationProof

/-! # The equivalence from quotient torsors to Frobenius twists -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint PresheafTorsor
open Langlands.GroupoidCardinality Langlands.ProfiniteCohomology

universe u

section Labels

variable (k : Type u) [Field k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
  {X : Over (Spec (CommRingCat.of k))} [a : SchemeAction G.toGrp X]
  {A B C : QuotientObject G.toGrp X}

private theorem sectionLabel_id (x : GeoSection k G A) :
    sectionLabel k G x x (𝟙 A) = 1 :=
  (A.P.action.eq_diff (A.P.action.one_act x)).symm

private theorem sectionLabel_comp (x : GeoSection k G A) (y : GeoSection k G B)
    (z : GeoSection k G C) (f : A ⟶ B) (g : B ⟶ C) :
    sectionLabel k G x z (f ≫ g) = sectionLabel k G y z g * sectionLabel k G x y f := by
  symm
  apply C.P.action.eq_diff
  change C.P.action.act (C.P.action.diff (g.e.hom.app _ y) z *
    B.P.action.diff (f.e.hom.app _ x) y) (g.e.hom.app _ (f.e.hom.app _ x)) = z
  rw [C.P.action.mul_act, ← g.equivariant, B.P.action.diff_act, C.P.action.diff_act]

end Labels

/-- The section functor is an equivalence and pulls the class of a twist
back to the class of the cocycle of any geometric section. -/
theorem quotientTwists : QuotientTwistsStatement.{u} := by
  intro k _ _ G _ X _ a hstab
  obtain ⟨hs, hc⟩ := schemeCocycle k G X a hstab
  refine ⟨hs, ?_⟩
  let := geometricAction k G a
  let σ := FiniteField.geometricFrobenius k (AlgebraicClosure k)
  obtain ⟨z, cl, hz, hfix, hconj, hcl⟩ := hc
  obtain ⟨realize, labels⟩ := torsorRealization k G X
  have sections := torsorDescent k G X
  let s (A : QuotientObject G.toGrp X) := Classical.choice (sections A).1
  -- Keep the section variable to compare different choices on the same torsor.
  let T (A : QuotientObject G.toGrp X) (x : GeoSection k G A) : SchemeTwists k G a :=
    ActionCategory.objEquiv _ _
      ⟨sectionPoint k G A x, sectionTwist k G A x σ, ((sections A).2 x).2.2 σ⟩
  have value (A : QuotientObject G.toGrp X) (x : GeoSection k G A)
      (g : Gal(AlgebraicClosure k/k)) :
      cocycleValue k G (z (T A x)) g = sectionTwist k G A x g := by
    obtain ⟨t, ht, _⟩ := ((sections A).2 x).2.1
    rw [(hz (T A x) t).mpr (ht σ)]
    exact ht g
  have maps (A B : QuotientObject G.toGrp X) (x : GeoSection k G A) (y : GeoSection k G B)
      (f : A ⟶ B) : sectionLabel k G x y f • (T A x).back = (T B y).back := by
    obtain ⟨e, he⟩ := labels A B x y
    rw [← he f]
    exact TwistedPoint.ext (e f).property.1 ((e f).property.2 σ).symm
  let arrow (A B : QuotientObject G.toGrp X) (x : GeoSection k G A) (y : GeoSection k G B)
      (f : A ⟶ B) : T A x ⟶ T B y := ⟨sectionLabel k G x y f, maps A B x y f⟩
  let F : QuotientObject G.toGrp X ⥤ SchemeTwists k G a := {
    obj A := T A (s A)
    map {A B} f := arrow A B (s A) (s B) f
    map_id A := Functor.Elements.hom_ext (sectionLabel_id k G (s A))
    map_comp {A B C} f g :=
      Functor.Elements.hom_ext (sectionLabel_comp k G (s A) (s B) (s C) f g) }
  have faithful : F.Faithful := by
    constructor
    intro A B f g h
    obtain ⟨e, he⟩ := labels A B (s A) (s B)
    apply e.injective
    apply Subtype.ext
    rw [he, he]
    exact congrArg (fun l : F.obj A ⟶ F.obj B => l.hom) h
  have full : F.Full := by
    constructor
    intro A B f
    obtain ⟨e, he⟩ := labels A B (s A) (s B)
    let h : geometricPoints k G := f.hom
    have hm : h • sectionPoint k G A (s A) = sectionPoint k G B (s B) :=
      congrArg TwistedPoint.point f.map_val
    -- A twist arrow controls the cocycles at every Galois element.
    have ht (g : Gal(AlgebraicClosure k/k)) : sectionTwist k G B (s B) g =
        h * sectionTwist k G A (s A) g * (g • h)⁻¹ := by
      rw [← value, ← value]
      exact hconj _ _ f g
    obtain ⟨l, hl⟩ := e.surjective ⟨h, hm, ht⟩
    refine ⟨l, Functor.Elements.hom_ext ?_⟩
    exact (he l).symm.trans (congrArg Subtype.val hl)
  have essSurj : F.EssSurj := by
    constructor
    intro t
    obtain ⟨A, x, hm, ht⟩ := realize t.back.point (z t) (hfix t)
    have he : T A x = t := by
      apply (ActionCategory.objEquiv _ _).symm.injective
      exact TwistedPoint.ext hm ((ht σ).trans ((hz t (z t)).mp rfl))
    refine ⟨A, ⟨?_⟩⟩
    exact asIso (arrow A A (s A) x (𝟙 A)) ≪≫ eqToIso he
  have : F.IsEquivalence := ⟨faithful, full, essSurj⟩
  refine ⟨s, F.asEquivalence, cl.pullback F, fun _ => ⟨rfl, rfl⟩, fun _ _ _ => rfl, ?_⟩
  intro A x
  exact ⟨z (T A x), value A x, (cl.invariant (arrow A A (s A) x (𝟙 A))).trans (hcl _)⟩

end Langlands.Ngo.Counting
