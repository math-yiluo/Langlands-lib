import Langlands.Representation.Exponents.ExactFamilyLengthTwoMatching
import Langlands.Representation.Filtration.ExactConstituentExtraction
import Langlands.Representation.Filtration.GradedRefinementProof
import Langlands.Representation.Parabolic.InductionFactorMatchingProof
import Langlands.Representation.CuspidalSupport.RefinedCuspidalInductionRankZero

/-! # Transport of matching Jordan–Hölder factors through an exact functor

If two smooth representations have the same composition factors with multiplicities and an
exact functor sends every subquotient of the first to a representation of finite length,
then their images have the same composition factors with multiplicities.
-/

noncomputable section

open CategoryTheory
open scoped MonoidAlgebra

namespace Langlands.Aubert.General.RepresentedParabolic

universe uG uH uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {H : Type uH} [Group H] [TopologicalSpace H]

/-- Finite length passes to actual subquotients. -/
theorem hasFiniteLength_of_isSubquotient {A B : SmoothRep.{0, uG, uV} ℂ G}
    (hA : A.HasFiniteLength) (h : SmoothRep.IsSubquotient B A) : B.HasFiniteLength := by
  obtain ⟨C, i, q, hi, hq⟩ := SmoothRep.isSubquotient_iff_exists.mp h
  have hC : C.HasFiniteLength := IsFiniteLength.of_injective
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (SmoothRep.hom i)) hA hi
  exact IsFiniteLength.of_surjective
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ (SmoothRep.hom q)) hC hq

/-- Finite length is invariant under isomorphism. -/
theorem hasFiniteLength_of_iso {A B : SmoothRep.{0, uG, uV} ℂ G} (e : A ≅ B)
    (hA : A.HasFiniteLength) : B.HasFiniteLength :=
  (repAsModuleEquiv (SmoothRep.equivOfIso e)).isFiniteLength hA

/-- An exact functor of smooth representations preserves zero morphisms. -/
theorem preservesZeroMorphisms_of_mapsShortExactIntertwiners
    (J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H)
    (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J) : J.PreservesZeroMorphisms := by
  refine ⟨fun A B => ?_⟩
  let Z := SmoothRep.subrepresentation A ⊥
  have hZ : Subsingleton Z := by
    refine ⟨?_⟩
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' : a = 0 := ha
    have hb' : b = 0 := hb
    subst ha' hb'
    rfl
  let g : A ⟶ Z := SmoothRep.ofHom 0
  let h : Z ⟶ B := SmoothRep.ofHom 0
  have hgh : (0 : A ⟶ B) = g ≫ h := by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    rfl
  have hJZ := subsingleton_obj_of_subsingleton hJ Z
  rw [hgh, J.map_comp]
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change SmoothRep.hom (J.map h) (SmoothRep.hom (J.map g) x) =
    SmoothRep.hom (0 : J.obj A ⟶ J.obj B) x
  rw [Subsingleton.elim (SmoothRep.hom (J.map g) x) 0, map_zero]
  rfl

/-- **Transport of matching factors.** Let `J` be an exact functor and let `A`, `B` have
the same Jordan–Hölder factors with multiplicities. If `J` sends every actual subquotient
of `A` to a representation of finite length, then `J A` and `J B` have the same
Jordan–Hölder factors with multiplicities. -/
theorem haveSameJordanHolderFactors_map_of_mapsShortExactIntertwiners
    (J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H)
    (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J)
    {A B : SmoothRep.{0, uG, uV} ℂ G}
    (h : HaveSameJordanHolderFactors (SmoothRep.toRep.obj A) (SmoothRep.toRep.obj B))
    (hfin : ∀ X : SmoothRep.{0, uG, uV} ℂ G, SmoothRep.IsSubquotient X A →
      (J.obj X).HasFiniteLength) :
    HaveSameJordanHolderFactors (SmoothRep.toRep.obj (J.obj A))
      (SmoothRep.toRep.obj (J.obj B)) := by
  let := preservesZeroMorphisms_of_mapsShortExactIntertwiners J hJ
  obtain ⟨n, s, t, -, -, e, he⟩ := h
  refine gradedJordanHolderRefinement ℂ H (J.obj A).obj (J.obj B).obj n
    (s.exactSmoothImage J) (t.exactSmoothImage J) e (fun i => ?_)
  obtain ⟨φ⟩ := he i
  let ψ : s.smoothGradedObject i ≅ t.smoothGradedObject (e i) := SmoothRep.mkIso φ
  let Φ : (s.exactSmoothImage J).smoothGradedObject i ≅
      (t.exactSmoothImage J).smoothGradedObject (e i) :=
    s.exactSmoothImageGradedIso J hJ i ≪≫ J.mapIso ψ ≪≫
      (t.exactSmoothImageGradedIso J hJ (e i)).symm
  have hfinX : ((s.exactSmoothImage J).smoothGradedObject i).HasFiniteLength :=
    hasFiniteLength_of_iso (s.exactSmoothImageGradedIso J hJ i).symm
      (hfin _ (s.smoothGradedObject_isSubquotient i))
  obtain ⟨m, hm⟩ := exists_hasCompositionSeriesLength_of_isFiniteLength _ hfinX
  exact FactorMatchingProof.haveSameJordanHolderFactors_of_equiv (SmoothRep.equivOfIso Φ) ⟨m, hm⟩

end Langlands.Aubert.General.RepresentedParabolic
