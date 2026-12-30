import Langlands.Stabilization.Local.WeightedPadic.TemperedTraceInputs
import Langlands.Stabilization.Local.WeightedPadic.TwistedDensity
import Langlands.Representation.Hecke.Convolution
import Mathlib.LinearAlgebra.Semisimple

/-! # Semisimple specialization and local densities for twisted distributions -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
open GroupScheme Endoscopy.SimultaneousTransfer HarmonicAnalysis BaseChange Hecke.TestFunction
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- The closure of a rational twisted orbit contains a point with semisimple
adjoint differential. -/
def SemisimpleSpecialization : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom],
    IsConnectedReductive G → ∀ (α : G ≅ G), FiniteGeometricOuterOrder α →
      ∀ p : rationalPoints G, ∃ s ∈ closure (Set.range fun x => (rationalTwist α).conj x p),
        (adjointDifferential α s).IsSemisimple

/-- Local integrability at semisimple points of an equivariant distribution
annihilating the kernel of left convolution on compactly supported functions on `G/K`. -/
def AdmissibleLocalDensity : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∀ T : Distribution (rationalPoints M.G),
    (∀ x f, T (pullback (twistedConjugationHomeomorph (rationalPoints.map M.α.hom) x) f) =
      (M.D.ω x : ℂ) * T f) →
    (∃ (K : OpenSubgroup (rationalPoints M.G)) (hK : IsCompact (K : Set (rationalPoints M.G))),
      ∀ f : SchwartzBruhat (rationalPoints M.G),
        (∀ g, convolution M.D.dg f (leftTranslate g (subgroupIndicator K hK)) = 0) → T f = 0) →
    ∀ s : rationalPoints M.G, (adjointDifferential M.α s).IsSemisimple →
      ∃ U : Set (rationalPoints M.G), IsOpen U ∧ s ∈ U ∧ ∃ d : rationalPoints M.G → ℂ,
        Integrable d M.D.dg ∧ ∀ f : SchwartzBruhat (rationalPoints M.G),
          Function.support (f : rationalPoints M.G → ℂ) ⊆ U →
            T f = ∫ y, f y * d y ∂M.D.dg

/-- Reduction to the orbit and distribution assertions, without a regularity hypothesis. -/
def CharacterReduction : Prop :=
  SemisimpleSpecialization → AdmissibleLocalDensity → Characters.{u}

#check SemisimpleSpecialization
#check AdmissibleLocalDensity
#check CharacterReduction

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
