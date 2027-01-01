import Langlands.ClassFieldTheory.Local.Artin.ArtinLift
import Langlands.Endoscopy.Cover.Levi.StabilizerRelations
import Langlands.Endoscopy.Cover.Levi.ReductionNorms
import Langlands.GaloisCohomology.Local.Arithmetic.SeparableClosure
import Langlands.Weil.Local.Assembly
import Mathlib.FieldTheory.SeparableClosure

/-! # Geometric Artin values on the Weil subgroups of a splitting field -/

namespace Langlands.Endoscopy.Cover

open Weil.Local.SepClosed ClassFieldTheory.Local.Artin
open GaloisCohomology.Local.IntermediateFieldStructure

universe v

/-- Finite-symbol normalization on every intermediate field, using the restriction of
its fixed valuation and the action on the specified separable closure. -/
def IsGeometricStabilizerFamily (F K : Type) [Field F] [Field K] [ValuativeRel F]
    [ValuativeRel K] [TopologicalSpace F] [TopologicalSpace K] [IsNonarchimedeanLocalField F]
    [IsNonarchimedeanLocalField K] [Algebra F K] [ValuativeExtension F K]
    [FiniteDimensional F K] [IsGalois F K] (Ω : Type v) [Field Ω] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower F K Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
    (q : localWeilGroup F Ω →ₜ* Gal(K/F))
    (art : Subgroup (localWeilGroup F Ω) → localWeilGroup F Ω → Kˣ) : Prop :=
  ∀ (E : IntermediateField F K) (w : localWeilGroup F Ω),
    w ∈ E.fixingSubgroup.comap q.toMonoidHom →
    ∃ (x : Eˣ) (σ : Gal(Ω/E)), Units.map E.val.toMonoidHom x = art (E.fixingSubgroup.comap q.toMonoidHom) w ∧
      (∀ z, σ z = localProjection F Ω w z) ∧ IsArithmeticArtinLift E Ω x⁻¹ σ

/-- Compatibility with the actual field norm for every tower in the splitting field. -/
def IsIntermediateNorm {F K : Type} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]
    {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Gal(K/F))
    (art : Subgroup W → W → Kˣ) : Prop :=
  ∀ (B E : IntermediateField F K) (h : B ≤ E),
    letI : Algebra B E := (IntermediateField.inclusion h).toAlgebra
    ∀ w ∈ E.fixingSubgroup.comap q.toMonoidHom, ∀ x : Eˣ,
      Units.map E.val.toMonoidHom x = art (E.fixingSubgroup.comap q.toMonoidHom) w →
      Units.map B.val.toMonoidHom (Units.map (Algebra.norm B : E →* B) x) = art (B.fixingSubgroup.comap q.toMonoidHom) w

/-- Actual Weil projection, abelianization and norm on all stabilizers at once. -/
def LocalStabilizerStatement : Prop :=
  ∀ (F K : Type) [Field F] [Field K] [ValuativeRel F] [ValuativeRel K]
    [TopologicalSpace F] [TopologicalSpace K] [IsNonarchimedeanLocalField F]
    [IsNonarchimedeanLocalField K] [Algebra F K] [ValuativeExtension F K]
    [FiniteDimensional F K] [IsGalois F K] (Ω : Type v) [Field Ω] [Algebra F Ω] [Algebra K Ω]
    [IsScalarTower F K Ω] [IsSepClosure F Ω] [IsSepClosed Ω],
    Continuous (algebraMap F K) →
    ∃ (q : localWeilGroup F Ω →ₜ* Gal(K/F))
      (art : Subgroup (localWeilGroup F Ω) → localWeilGroup F Ω → Kˣ),
      (∀ w, q w = (localProjection F Ω w).restrictNormal K) ∧ Function.Surjective q ∧
      IsStabilizerAbelianization q art ∧ IsGeometricStabilizerFamily F K Ω q art ∧
      IsIntermediateNorm q art ∧ (TransversalNormStatement.{0} → IsStabilizerNorm q art)

end Langlands.Endoscopy.Cover
