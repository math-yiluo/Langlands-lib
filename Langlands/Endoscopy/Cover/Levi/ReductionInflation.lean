import Langlands.Endoscopy.Cover.Levi.ReductionNorms
import Langlands.Endoscopy.Cover.Levi.StabilizerArtin

/-! # Inflation along a reduction and the quadratic norm condition -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme AdmissibleSet

universe u v w z l

/-- Compatibility of the two quadratic norm tests on the pair fields.
An asymmetric source index imposes no condition. -/
def CoverDatum.IsQuadraticReduction {F K : Type u} [Field F] [Field K] [Algebra F K]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} {A : Type w}
    [Finite R] [Finite A] (D : CoverDatum F K S R) (E : CoverDatum F K T A)
    (π : Reduction D.toAdmissibleSet E.toAdmissibleSet) : Prop :=
  ∀ a, D.Symmetric a → ∀ x ∈ D.pairUnits a, E.IsNorm (π a) (π.norm a x) ↔ D.IsNorm a x

/-- Reciprocity, quadratic restriction and continuous inflation. The norm and
inflation only depend on the signed indices, independently of the labels. -/
def ReductionInflationStatement : Prop :=
  ∀ {F K : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} {A : Type w} [Finite R] [Finite A]
    (D : CoverDatum F K S R) (E : CoverDatum F K T A)
    (π : Reduction D.toAdmissibleSet E.toAdmissibleSet),
    (∀ a, Continuous (π.norm a)) ∧
    (∀ χ, E.IsCharacterFamily χ → D.IsCharacterFamily (π.inflate χ)) ∧
    (∀ χ, E.IsContinuous χ → D.IsContinuous (π.inflate χ)) ∧
    (∀ ζ, E.IsZeta ζ → D.IsZeta (π.inflate ζ)) ∧
    (D.IsQuadraticReduction E π → ∀ χ, E.IsChi χ → D.IsChi (π.inflate χ)) ∧
    (∀ χ ψ, π.inflate (χ * ψ) = π.inflate χ * π.inflate ψ ∧
      π.inflate (χ / ψ) = π.inflate χ / π.inflate ψ) ∧
    (∀ χ a, ∀ x ∈ D.fieldUnits a, (Reduction.id D.toAdmissibleSet).inflate χ a x = χ a x) ∧
    (∀ {B : Type z} [Finite B] {G : AdmissibleSet Gal(K/F) B}
      (ρ : Reduction E.toAdmissibleSet G) χ a, ∀ x ∈ D.fieldUnits a,
      (ρ.comp π).inflate χ a x = π.inflate (ρ.inflate χ) a x) ∧
    ∀ {W : Type l} [Group W] [TopologicalSpace W] (q : W →ₜ* Gal(K/F))
      (art : Subgroup W → W → Kˣ), IsStabilizerNorm q art →
      (∀ a, D.weilFix q a ≤ E.weilFix q (π a) ∧
        ∀ v ∈ D.weilFix q a, art (E.weilFix q (π a)) v = π.norm a (art (D.weilFix q a) v)) ∧
      (Function.Surjective q → D.IsArtinFamily q art → E.IsArtinFamily q art →
        (∃ χ, D.IsChi χ) → (∃ χ, E.IsChi χ) → D.IsQuadraticReduction E π)

end Langlands.Endoscopy.Cover
