import Langlands.Endoscopy.Cover.Levi.ReductionOrbits
import Mathlib.RingTheory.Norm.Transitivity

/-! # Fixed fields and norms for a reduction of signed sets -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme IntermediateField
open scoped Classical

universe u v w z

namespace AdmissibleSet.Reduction

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {R : Type v} {A : Type w} [Finite R] [Finite A]
  {D : AdmissibleSet Gal(K/F) R} {E : AdmissibleSet Gal(K/F) A} (π : Reduction D E)

/-- The product over left cosets, used on the units fixed by the source stabilizer. -/
def norm (a : R) : Kˣ →* Kˣ := ∏ s ∈ π.normReps a, Units.map (s : K →* K)

/-- Inflation of χ-data and ζ-data. Values off the index fields are immaterial. -/
def inflate (χ : A → Kˣ → ℂˣ) (a : R) (x : Kˣ) : ℂˣ := χ (π a) (π.norm a x)

/-- The restriction isomorphism of the two quadratic Galois groups,
expressed by equality after embedding the fields in the common extension. -/
def IsPairRestriction (a : R) : Prop :=
  let L := fixedField (D.indexFix a)
  let B := fixedField (D.pairFix a)
  let M := fixedField (E.indexFix (π a))
  let C := fixedField (E.pairFix (π a))
  letI : Algebra B L := (inclusion (fixedField_le (show D.indexFix a ≤ D.pairFix a from
    fun _ h => Or.inl h))).toAlgebra
  letI : Algebra C M := (inclusion (fixedField_le (show E.indexFix (π a) ≤ E.pairFix (π a) from
    fun _ h => Or.inl h))).toAlgebra
  ∃ e : Gal(L/B) ≃* Gal(M/C), ∀ σ x y, (x : L).val = (y : M).val →
    (σ x).val = (e σ y).val

end AdmissibleSet.Reduction

open AdmissibleSet AdmissibleSet.Reduction

/-- The norm between fixed fields as a product over restrictions of automorphisms,
including when the smaller stabilizer is not normal. -/
def TransversalNormStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    {H J : Subgroup Gal(K/F)} (h : H ≤ J) {U : Finset Gal(K/F)}, IsTransversal H J U →
    let L := fixedField H
    let B := fixedField J
    letI : Algebra B L := (inclusion (fixedField_le h)).toAlgebra
    ∀ y : Lˣ, (∏ s ∈ U, Units.map (s : K →* K) (Units.map (algebraMap L K : L →* K) y)) =
      Units.map (algebraMap B K : B →* K) (Units.map (Algebra.norm B : L →* B) y)

/-- Kaletha, Corollary 5.3.3(1)–(3), with equivariance and tower formulas for
use in inflation and on the coordinates of the double cover. -/
def ReductionNormsStatement : Prop :=
  TransversalNormStatement.{u} ∧
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} {A : Type w} [Finite R] [Finite A]
    (D : CoverDatum F K S R) (E : CoverDatum F K T A)
    (π : Reduction D.toAdmissibleSet E.toAdmissibleSet) (a : R),
    let H := D.indexFix a
    let J := E.indexFix (π a)
    let P := D.pairFix a
    let Q := E.pairFix (π a)
    (∀ x ∈ D.fieldUnits a, π.norm a x ∈ E.fieldUnits (π a) ∧
      (∀ U, IsTransversal H J U → π.norm a x = ∏ s ∈ U, Units.map (s : K →* K) x) ∧
      π.norm (D.neg a) x = π.norm a x ∧
      (∀ s : Gal(K/F), π.norm (D.act s a) (Units.map (s : K →* K) x) =
        Units.map (s : K →* K) (π.norm a x)) ∧
      (Reduction.id D.toAdmissibleSet).norm a x = x ∧
      ∀ {I : Type z} [Finite I] {G : AdmissibleSet Gal(K/F) I} (ρ : Reduction E.toAdmissibleSet G),
        (ρ.comp π).norm a x = ρ.norm (π a) (π.norm a x)) ∧
    (D.Symmetric a → fixedField H = fixedField P ⊔ fixedField J ∧
      fixedField Q = fixedField P ⊓ fixedField J ∧ π.IsPairRestriction a ∧
      ∀ x ∈ D.pairUnits a, π.norm a x ∈ E.pairUnits (π a) ∧
        ∀ U, IsTransversal P Q U → π.norm a x = ∏ s ∈ U, Units.map (s : K →* K) x)

end Langlands.Endoscopy.Cover
