import Langlands.Endoscopy.LieGlobal.LieOrbital
import Langlands.Endoscopy.LieGlobal.IntegratedPoisson

/-! # Orbital expansions of the two sides of Poisson summation -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints Global.RankinSelbergGlobal GroupScheme

universe u v

/-- A family without rational conjugacy repetitions covering every
orbit with some nonzero value. Extra orbits are allowed. -/
def CoversLieOrbits {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    (f : Additive (lieKernel G (Adeles k)) → ℂ)
    {I : Type v} (r : I → Additive (lieKernel G k)) : Prop :=
  (∀ i j, (∃ a : RationalGroupPoints k G, adjoint G k a (r i) = r j) → i = j) ∧
  ∀ (g : normOneSubgroup k G) (X : Additive (lieKernel G k)),
    conjugateValue g.val⁻¹ f X ≠ 0 →
      ∃ i, ∃ a : RationalGroupPoints k G, adjoint G k a (r i) = X

/-- Every compatible choice on a covering family gives a convergent
orbital expansion with the indicated value. -/
def HasLieOrbitalExpansion {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (f : Additive (lieKernel G (Adeles k)) → ℂ)
    (s : ℂ) : Prop :=
  ∀ {I : Type v} (r : I → Additive (lieKernel G k)), CoversLieOrbits f r →
    ∀ M : ∀ i, LieOrbitalMeasures (r i),
      (∀ i, (M i).Converges f ∧
        ((∃ g : normOneSubgroup k G, conjugateValue g.val⁻¹ f (r i) ≠ 0) →
          (M i).rational Set.univ ≠ ⊤)) ∧
      HasSum (fun i => (M i).term f) s

/-- Either test may use its own rational representatives and measures.
Both orbital series sum to the original theta integral. -/
def OrbitalPoissonStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {n : ℕ} (c : Lie.FiniteCoordinates G n) (B : RationalGL k n), IsInvariantGram c B →
    ∀ (ψ : AddChar (Adeles k) ℂ), IsStandardAdditiveCharacter k ψ →
    ∀ f, IsLieSchwartz c f → EllipticContributions f →
      EllipticContributions (lieFourier c B ψ f) →
      let s := ∫ z, lieTheta f z ∂normOneRationalQuotientHaarMeasure k G
      HasLieOrbitalExpansion.{u,v} f s ∧
      HasLieOrbitalExpansion.{u,v} (lieFourier c B ψ f) s

end Langlands.Endoscopy.LieGlobal
