import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! # Finite descent of algebraic field-valued points -/

open AlgebraicGeometry CategoryTheory IsLocalRing
open CategoryTheory.Limits

namespace Langlands.Geometry

universe u

set_option autoImplicit false

private theorem spec_field_stalk_iso {K : Type u} [Field K] (x : Spec (.of K)) :
    ∃ e : CommRingCat.of K ≅ (Spec (.of K)).presheaf.stalk x,
      Spec.map e.hom = (Spec (.of K)).fromSpecStalk x := by
  obtain rfl : x = closedPoint K := Subsingleton.elim _ _
  exact ⟨(stalkClosedPointIso (.of K)).symm, Spec_stalkClosedPointIso _⟩

private theorem exists_residue_structure_map {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] (x : X) :
    ∃ a : CommRingCat.of K ⟶ X.residueField x, a.hom.EssFiniteType ∧
      Spec.map a = X.fromSpecResidueField x ≫ p := by
  obtain ⟨e, he⟩ := spec_field_stalk_iso (p x)
  refine ⟨e.hom ≫ p.stalkMap x ≫ X.residue x, ?_, ?_⟩
  · have h₁ : e.hom.hom.EssFiniteType :=
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso e.hom).2).essFiniteType
    have h₂ : (X.residue x).hom.EssFiniteType :=
      (RingHom.FiniteType.of_surjective _ (X.residue_surjective x)).essFiniteType
    simp only [CommRingCat.hom_comp]
    exact h₁.comp ((LocallyOfFiniteType.stalkMap p x).comp h₂)
  · rw [Scheme.fromSpecResidueField, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
      ← he]
    simp only [Spec.map_comp, Category.assoc]

private theorem finite_of_algebraic_factorization {K L Ω : Type u} [Field K] [Field L]
    [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] (a : K →+* L) (b : L →+* Ω)
    (ha : a.EssFiniteType) (hab : b.comp a = algebraMap K Ω) :
    letI : Algebra K L := a.toAlgebra
    Module.Finite K L := by
  let : Algebra K L := a.toAlgebra
  let i : L →ₐ[K] Ω := { b with commutes' := fun k ↦ DFunLike.congr_fun hab k }
  have : Algebra.EssFiniteType K L := ha
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_injective i i.injective
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

/-- A point over an algebraic extension of the base field of a locally finite type
scheme factors over the base through a finite field extension. -/
theorem exists_finite_field_point_descent {K Ω : Type u} [Field K] [Field Ω]
    [Algebra K Ω] [Algebra.IsAlgebraic K Ω] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] (s : Spec (.of Ω) ⟶ X)
    (hs : s ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K Ω))) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L)
      (i : L →ₐ[K] Ω) (t : Spec (.of L) ⟶ X),
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ t = s ∧
        t ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
  let x := s (closedPoint Ω)
  obtain ⟨a, hfinite, ha⟩ := exists_residue_structure_map p x
  let b := X.descResidueField (Scheme.stalkClosedPointTo s)
  have hb : Spec.map b ≫ X.fromSpecResidueField x = s :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω X s
  have hab : a ≫ b = CommRingCat.ofHom (algebraMap K Ω) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ha, ← Category.assoc, hb, hs]
  have hcomp : b.hom.comp a.hom = algebraMap K Ω := by
    simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom] using
      congrArg CommRingCat.Hom.hom hab
  let : Algebra K (X.residueField x) := a.hom.toAlgebra
  let i : X.residueField x →ₐ[K] Ω :=
    { b.hom with commutes' := fun k ↦ DFunLike.congr_fun hcomp k }
  exact ⟨X.residueField x, inferInstance, inferInstance,
    finite_of_algebraic_factorization a.hom b.hom hfinite hcomp, i,
    X.fromSpecResidueField x, hb, ha.symm⟩

/-- A factorization through a finite extension of the intermediate base field,
with compatibility on the point and the structural morphism. -/
def HasFiniteFieldPointDescent {k K Ω : Type u} [Field k] [Field K]
    [Field Ω] [Algebra K Ω] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (e : k →+* K) (s : Spec (.of Ω) ⟶ X) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L)
      (i : L →ₐ[K] Ω) (t : Spec (.of L) ⟶ X),
      Spec.map (CommRingCat.ofHom i.toRingHom) ≫ t = s ∧
        t ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap K L).comp e))

/-- Finite descent can be carried out over an intermediate base field. -/
theorem exists_finite_field_point_descent_over {k K Ω : Type u} [Field k] [Field K]
    [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (e : k →+* K) (s : Spec (.of Ω) ⟶ X)
    (hs : s ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap K Ω).comp e))) :
    HasFiniteFieldPointDescent p e s := by
  let g := Spec.map (CommRingCat.ofHom e)
  let b := Spec.map (CommRingCat.ofHom (algebraMap K Ω))
  have h : s ≫ p = b ≫ g := by
    rw [hs, ← Spec.map_comp]
    rfl
  obtain ⟨L, _, _, hL, i, t, ht, ht'⟩ := exists_finite_field_point_descent
    (pullback.snd p g) (pullback.lift s b h) (pullback.lift_snd _ _ _)
  refine ⟨L, _, _, hL, i, t ≫ pullback.fst p g, ?_, ?_⟩
  · rw [← Category.assoc, ht, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, ht', ← Spec.map_comp]
    rfl

end Langlands.Geometry
