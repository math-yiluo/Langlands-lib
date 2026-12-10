import Langlands.Representation.Parabolic.OppositeRefinementTransitivityProof
import Langlands.Representation.Parabolic.OppositeRefinementExactnessProof
import Langlands.Representation.Classification.CuspidalJacquetFunctorExactnessProof
import Langlands.Representation.Geometric.OppositeRefinedFiltrationGraded

/-!
# The composed opposite Jacquet functor is exact

The normalized composed opposite Jacquet quotient of `GL_n`, from smooth
representations to algebraic representations of a refined Levi subgroup, is an
additive functor preserving surjections and injections.
-/

noncomputable section

open CategoryTheory Representation

namespace Langlands.ComposedOppositeJacquet

open GeneralLinear Geometric

universe uF uW

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

/-- The normalized composed opposite Jacquet quotient as a functor from smooth
representations of `GL_n(F)` to algebraic representations of the refined Levi. -/
def functor :
    letI := T.topology
    SmoothRep.{0, uF, uW} ℂ (GeneralLinear n F.Carrier) ⥤
      Rep.{uW} ℂ (refinedLevi F.Carrier B S) := by
  let := T.topology
  exact {
    obj := fun A => Rep.of (T.normalizedComposedOppositeJacquet B S A.representation)
    map := fun f => Rep.ofHom
      (T.normalizedComposedOppositeJacquetMap B S (SmoothRep.hom f))
    map_id := by intros; ext x; rfl
    map_comp := by intros; ext x; rfl }

theorem functor_obj
    (A : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear n F.Carrier)) :
    letI := T.topology
    (functor.{uF, uW} T B S).obj A =
      Rep.of (T.normalizedComposedOppositeJacquet B S A.representation) := rfl

instance functor_additive :
    letI := T.topology
    (functor.{uF, uW} T B S).Additive := by
  let := T.topology
  refine ⟨?_⟩
  intro A C f g
  ext x
  obtain ⟨v, rfl⟩ := Parabolic.composedOppositeJacquetMk_surjective B S
    A.representation x
  change Parabolic.composedOppositeJacquetMk B S C.representation
    ((SmoothRep.hom f) v + (SmoothRep.hom g) v) = _
  exact map_add (Parabolic.composedOppositeJacquetMk B S C.representation) _ _

instance functor_preservesEpimorphisms :
    letI := T.topology
    (functor.{uF, uW} T B S).PreservesEpimorphisms := by
  let := T.topology
  refine ⟨?_⟩
  intro A C f hf
  apply (Rep.epi_iff_surjective _).mpr
  change Function.Surjective (Coinvariants.map _ _
    (Jacquet.restrictMap (SmoothRep.hom f)
      (Parabolic.composedOppositeUnipotent F.Carrier B S)))
  exact coinvariants_map_surjective _ ((SmoothRep.epi_iff_surjective f).mp hf)

/-- Exactness in the middle on the canonical short exact sequence of a
subrepresentation, by right exactness of coinvariants. -/
theorem functor_range_subtype_eq_ker_mkQ
    (I : letI := T.topology; SmoothRep.{0, uF, uW} ℂ (GeneralLinear n F.Carrier))
    (U : letI := T.topology; Subrepresentation I.representation) :
    letI := T.topology
    LinearMap.range ((functor.{uF, uW} T B S).map (SmoothRep.subtype I U)).hom.toLinearMap =
      LinearMap.ker ((functor.{uF, uW} T B S).map (SmoothRep.mkQ I U)).hom.toLinearMap := by
  let := T.topology
  let N := Parabolic.composedOppositeUnipotent F.Carrier B S
  have hex : LinearMap.range (SmoothRep.hom (SmoothRep.subtype I U)).toLinearMap =
      LinearMap.ker (SmoothRep.hom (SmoothRep.mkQ I U)).toLinearMap := by
    change LinearMap.range U.toSubmodule.subtype = LinearMap.ker U.toSubmodule.mkQ
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  exact coinvariants_map_range_eq_ker
    (Jacquet.restrictMap (SmoothRep.hom (SmoothRep.subtype I U)) N)
    (Jacquet.restrictMap (SmoothRep.hom (SmoothRep.mkQ I U)) N)
    (SmoothRep.mkQ_surjective I U) hex

/-- On iterated classes, the composed map is the refined map of the coarse map,
through the transitivity equivalences. -/
theorem composedMap_transitivity
    {A C : Rep.{uW} ℂ (GeneralLinear n F.Carrier)} (f : A.ρ.IntertwiningMap C.ρ)
    (EA : (T.normalizedRefinedOppositeJacquet B S
        (CuspidalJacquetMultiplicity.oppositeJacquet T B A).ρ).Equiv
      (T.normalizedComposedOppositeJacquet B S A.ρ))
    (hEA : ∀ v : A, EA (refinedOppositeJacquetMk B S
        (CuspidalJacquetMultiplicity.oppositeJacquet T B A).ρ
        (Jacquet.mk A.ρ (B.oppositeUnipotentSubgroup F.Carrier) v)) =
      Parabolic.composedOppositeJacquetMk B S A.ρ v)
    (EC : (T.normalizedRefinedOppositeJacquet B S
        (CuspidalJacquetMultiplicity.oppositeJacquet T B C).ρ).Equiv
      (T.normalizedComposedOppositeJacquet B S C.ρ))
    (hEC : ∀ v : C, EC (refinedOppositeJacquetMk B S
        (CuspidalJacquetMultiplicity.oppositeJacquet T B C).ρ
        (Jacquet.mk C.ρ (B.oppositeUnipotentSubgroup F.Carrier) v)) =
      Parabolic.composedOppositeJacquetMk B S C.ρ v)
    (x : RefinedOppositeJacquetModule B S
      (CuspidalJacquetMultiplicity.oppositeJacquet T B A).ρ) :
    T.normalizedComposedOppositeJacquetMap B S f (EA x) =
      EC (T.normalizedRefinedOppositeJacquetMap B S
        (CuspidalJacquetMultiplicity.oppositeMap T B f) x) := by
  obtain ⟨y, rfl⟩ := refinedOppositeJacquetMk_surjective B S
    (CuspidalJacquetMultiplicity.oppositeJacquet T B A).ρ x
  obtain ⟨v, rfl⟩ := Jacquet.mk_surjective A.ρ (B.oppositeUnipotentSubgroup F.Carrier) y
  rw [hEA]
  exact (hEC (f v)).symm

instance functor_preservesMonomorphisms :
    letI := T.topology
    (functor.{uF, uW} T B S).PreservesMonomorphisms := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  refine ⟨?_⟩
  intro A C f hf
  apply (Rep.mono_iff_injective _).mpr
  obtain ⟨EA, hEA⟩ := Parabolic.normalizedOppositeRefinementTransitivity p F T n B S A.obj
  obtain ⟨EC, hEC⟩ := Parabolic.normalizedOppositeRefinementTransitivity p F T n B S C.obj
  have hcoarse : Function.Injective
      (CuspidalJacquetMultiplicity.oppositeMap T B (SmoothRep.hom f)) := by
    have hm : Mono ((CuspidalJacquetMultiplicity.oppositeFunctor.{uF, uW} T B).map f) :=
      inferInstance
    exact (Rep.mono_iff_injective _).mp hm
  have hsmooth : IsSmooth (CuspidalJacquetMultiplicity.oppositeJacquet T B C.obj).ρ :=
    Geometric.isSmooth_oppositeJacquet T B C.obj C.isSmooth
  have hrefined := T.normalizedRefinedOppositeJacquetMap_injective B S
    (CuspidalJacquetMultiplicity.oppositeMap T B (SmoothRep.hom f)) hsmooth hcoarse
  intro y₁ y₂ hy
  obtain ⟨x₁, rfl⟩ := EA.surjective y₁
  obtain ⟨x₂, rfl⟩ := EA.surjective y₂
  change T.normalizedComposedOppositeJacquetMap B S (SmoothRep.hom f) (EA x₁) =
    T.normalizedComposedOppositeJacquetMap B S (SmoothRep.hom f) (EA x₂) at hy
  rw [composedMap_transitivity T B S (SmoothRep.hom f) EA hEA EC hEC,
    composedMap_transitivity T B S (SmoothRep.hom f) EA hEA EC hEC] at hy
  exact congrArg EA (hrefined (EC.injective hy))

end Langlands.ComposedOppositeJacquet
