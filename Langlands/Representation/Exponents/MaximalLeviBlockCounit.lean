import Langlands.Representation.Exponents.LeviFrobeniusReciprocityProof
import Langlands.Representation.Category.ExactFunctor
import Langlands.Representation.Category.Abelian
import Langlands.Representation.CuspidalSupport.LeviInductionEndEmbedding

/-! # The evaluation counit of normalized parabolic induction

For a represented parabolic `P = MN`, the evaluation-at-`1` map `r_P^G i_P^G X → X` is the
counit of Frobenius reciprocity. This module chooses it from the published
`leviFrobeniusReciprocity`, proves the evaluation formula, its naturality, that every
reciprocity map is the counit after the Jacquet functor, and the resulting fullness
criterion: a map `i_P X → i_P X'` is induced from `g : X → X'` as soon as its Frobenius
transform is `g` after the counit.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

section Counit

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G P M U : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance blockCounitPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  (hG : IsConnectedReductive G) (p : P ⟶ G) (l : M ⟶ P) (r : U ⟶ P)
  (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
  (hr : LeviSubgroup.IsGeometricUnipotentRadical r) (hmul : IsIso (subgroupMultiplication l r))

/-- The counit `r_P^G i_P^G X → X` of Frobenius reciprocity: the image of the identity of
`i_P^G X` under the published reciprocity equivalence. -/
def leviCounit
    (X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)) :
    letI := leviPointTopology l hl
    (leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).obj
      ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X) ⟶ X :=
  letI := leviPointTopology l hl
  SmoothRep.ofHom ((Classical.choose (leviFrobeniusReciprocity.{u, max u v, max u v} k G hG
    P M U p l r hp hl hr hmul ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X)
      X)) (Representation.IntertwiningMap.id _))

/-- The counit is evaluation at `1`. -/
theorem leviCounit_mk
    (X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M))
    (f : letI := leviPointTopology l hl
      (leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X) :
    letI := leviPointTopology l hl
    SmoothRep.hom (leviCounit.{u, v} hG p l r hp hl hr hmul X)
        (Jacquet.Localization.mk
          ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X).representation
          (pointImage (r ≫ p)) 1 f) =
      Induction.eval (pointImage p)
        (inducingRepresentation
          (isSemidirectDecomposition_pointImage p l r hp.isClosedSubgroup hr hmul)
          (isClosed_pointImage_comp p r hp.isClosedSubgroup hr.1.isClosedSubgroup)
          (SmoothRep.pullback (leviPointsEquiv p l hp hl).symm X)) f 1 :=
  letI := leviPointTopology l hl
  (Classical.choose_spec (leviFrobeniusReciprocity.{u, max u v, max u v} k G hG P M U p l r
    hp hl hr hmul ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X) X)) _ f

/-- The counit is the only map `r_P i_P X → X` given by evaluation at `1`. -/
theorem leviCounit_eq_of_mk
    {X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)}
    (ε : letI := leviPointTopology l hl
      (leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).obj
        ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X) ⟶ X)
    (hε : letI := leviPointTopology l hl
      ∀ f : (leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X,
        SmoothRep.hom ε (Jacquet.Localization.mk
            ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X).representation
            (pointImage (r ≫ p)) 1 f) =
          Induction.eval (pointImage p)
            (inducingRepresentation
              (isSemidirectDecomposition_pointImage p l r hp.isClosedSubgroup hr hmul)
              (isClosed_pointImage_comp p r hp.isClosedSubgroup hr.1.isClosedSubgroup)
              (SmoothRep.pullback (leviPointsEquiv p l hp hl).symm X)) f 1) :
    ε = leviCounit.{u, v} hG p l r hp hl hr hmul X := by
  let := leviPointTopology l hl
  apply SmoothRep.hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  obtain ⟨f, rfl⟩ := Jacquet.Localization.mk_surjective _ _ _ y
  change SmoothRep.hom ε (Jacquet.Localization.mk
      ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X).representation
      (pointImage (r ≫ p)) 1 f) =
    SmoothRep.hom (leviCounit.{u, v} hG p l r hp hl hr hmul X) (Jacquet.Localization.mk
      ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X).representation
      (pointImage (r ≫ p)) 1 f)
  rw [hε, leviCounit_mk]

/-- Naturality of the counit: `ε_{X'} ∘ r_P(i_P g) = g ∘ ε_X`. -/
theorem leviCounit_naturality
    {X X' : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)}
    (g : X ⟶ X') :
    letI := leviPointTopology l hl
    (leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).map
        ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).map g) ≫
      leviCounit.{u, v} hG p l r hp hl hr hmul X' =
      leviCounit.{u, v} hG p l r hp hl hr hmul X ≫ g := by
  let := leviPointTopology l hl
  apply SmoothRep.hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  obtain ⟨f, rfl⟩ := Jacquet.Localization.mk_surjective _ _ _ y
  change SmoothRep.hom (leviCounit.{u, v} hG p l r hp hl hr hmul X')
      (Jacquet.Localization.mk
        ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X').representation
        (pointImage (r ≫ p)) 1
        (SmoothRep.hom ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).map g) f)) =
    SmoothRep.hom g (SmoothRep.hom (leviCounit.{u, v} hG p l r hp hl hr hmul X)
      (Jacquet.Localization.mk
        ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X).representation
        (pointImage (r ≫ p)) 1 f))
  rw [leviCounit_mk, leviCounit_mk]
  rfl

/-- Every map `r_P π → X'` given by the evaluation formula is the counit after the Jacquet
functor: `e F = ε_{X'} ∘ r_P F`. -/
theorem leviReciprocity_eq_jacquet_comp_counit
    (π : SmoothRep.{0, u, max u v} ℂ (rationalPoints G))
    (X' : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M))
    (F : π ⟶ (leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X')
    (h : letI := leviPointTopology l hl
      ((leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).obj π).representation.IntertwiningMap
        X'.representation)
    (hh : letI := leviPointTopology l hl
      ∀ x : π, h (Jacquet.Localization.mk π.representation (pointImage (r ≫ p)) 1 x) =
      Induction.eval (pointImage p)
        (inducingRepresentation
          (isSemidirectDecomposition_pointImage p l r hp.isClosedSubgroup hr hmul)
          (isClosed_pointImage_comp p r hp.isClosedSubgroup hr.1.isClosedSubgroup)
          (SmoothRep.pullback (leviPointsEquiv p l hp hl).symm X'))
        (SmoothRep.hom F x) 1) :
    letI := leviPointTopology l hl
    SmoothRep.ofHom h =
      (leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).map F ≫
        leviCounit.{u, v} hG p l r hp hl hr hmul X' := by
  let := leviPointTopology l hl
  apply SmoothRep.hom_ext'
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := Jacquet.Localization.mk_surjective _ _ _ y
  change h (Jacquet.Localization.mk π.representation (pointImage (r ≫ p)) 1 x) =
    SmoothRep.hom (leviCounit.{u, v} hG p l r hp hl hr hmul X')
      (Jacquet.Localization.mk
        ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X').representation
        (pointImage (r ≫ p)) 1 (SmoothRep.hom F x))
  rw [hh, leviCounit_mk]

/-- Frobenius injectivity in counit form: a map `F : i_P X → i_P X'` whose Frobenius transform
`ε_{X'} ∘ r_P F` equals `g ∘ ε_X` is `i_P g`. -/
theorem leviInduction_map_eq_of_counit
    {X X' : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)}
    (F : (leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X ⟶
      (leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X')
    (g : X ⟶ X')
    (hF : letI := leviPointTopology l hl
      (leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).map F ≫
        leviCounit.{u, v} hG p l r hp hl hr hmul X' =
        leviCounit.{u, v} hG p l r hp hl hr hmul X ≫ g) :
    F = (leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).map g := by
  let := leviPointTopology l hl
  obtain ⟨e, he⟩ := leviFrobeniusReciprocity.{u, max u v, max u v} k G hG P M U p l r
    hp hl hr hmul ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X) X'
  have h1 := leviReciprocity_eq_jacquet_comp_counit.{u, v} hG p l r hp hl hr hmul _ X' F
    (e (SmoothRep.hom F)) (he _)
  have h2 := leviReciprocity_eq_jacquet_comp_counit.{u, v} hG p l r hp hl hr hmul _ X'
    ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).map g)
    (e (SmoothRep.hom ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).map g))) (he _)
  rw [leviCounit_naturality, ← hF] at h2
  rw [← h1] at h2
  have h3 : e (SmoothRep.hom F) =
      e (SmoothRep.hom ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).map g)) := by
    have := congrArg SmoothRep.hom h2
    simpa using this.symm
  exact SmoothRep.hom_ext' (e.injective h3)

/-- The fullness criterion: if on a class `C` of representations of `M(F)` every map
`r_P i_P X → X'` factors through the counit `ε_X`, then `i_P` is full on `C`. -/
theorem leviInduction_full_of_factor
    (C : letI := leviPointTopology l hl
      ObjectProperty (SmoothRep.{0, u, max u v} ℂ (rationalPoints M)))
    (hC : letI := leviPointTopology l hl
      ∀ X X' : SmoothRep.{0, u, max u v} ℂ (rationalPoints M), C X → C X' →
        ∀ h : (leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).obj
            ((leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).obj X) ⟶ X',
          ∃ g : X ⟶ X', h = leviCounit.{u, v} hG p l r hp hl hr hmul X ≫ g) :
    letI := leviPointTopology l hl
    (C.ι ⋙ leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).Full := by
  let := leviPointTopology l hl
  refine ⟨fun {X X'} F => ?_⟩
  obtain ⟨g, hg⟩ := hC X.obj X'.obj X.property X'.property
    ((leviJacquetFunctor.{u, max u v} p l r hp hr hl hmul).map F ≫
      leviCounit.{u, v} hG p l r hp hl hr hmul X'.obj)
  exact ⟨ObjectProperty.homMk g,
    (leviInduction_map_eq_of_counit.{u, v} hG p l r hp hl hr hmul F g hg).symm⟩

/-- The counit is an epimorphism: if `ε_X ≫ a = ε_X ≫ b`, then `i_P a` and `i_P b` have the
same Frobenius transform, so they agree, and `a = b` since induction is faithful. -/
theorem leviCounit_epi
    (X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)) :
    Epi (leviCounit.{u, v} hG p l r hp hl hr hmul X) := by
  let := leviPointTopology l hl
  have := leviInductionFunctor_faithful.{u, max u v} p l r hp hr hl hmul
  refine ⟨fun {Y} a b hab => ?_⟩
  apply (leviInductionFunctor.{u, max u v} p l r hp hr hl hmul).map_injective
  apply leviInduction_map_eq_of_counit.{u, v} hG p l r hp hl hr hmul
  rw [leviCounit_naturality, hab]

/-- The counit `r_P i_P X → X` is surjective. -/
theorem leviCounit_surjective
    (X : letI := leviPointTopology l hl; SmoothRep.{0, u, max u v} ℂ (rationalPoints M)) :
    letI := leviPointTopology l hl
    Function.Surjective (SmoothRep.hom (leviCounit.{u, v} hG p l r hp hl hr hmul X)) :=
  letI := leviPointTopology l hl
  (SmoothRep.epi_iff_surjective _).mp (leviCounit_epi.{u, v} hG p l r hp hl hr hmul X)

end Counit

end Langlands.Aubert.General.RepresentedParabolic
