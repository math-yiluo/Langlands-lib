import Langlands.Endoscopy.LieGlobal.OrbitalPoisson
import Langlands.Endoscopy.LieGlobal.ToralDescent

/-! # Orbital Poisson summation with elliptic support at auxiliary projections -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints Global.RankinSelbergGlobal GroupScheme

universe u

/-- A field projection on which every nonzero value has elliptic torus centralizer. -/
def HasEllipticProjection {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    (f : Additive (lieKernel G (Adeles k)) → ℂ) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : CharZero K) (π : Adeles k →ₐ[k] K)
    (_ : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom),
    ∀ y, f y ≠ 0 → HasEllipticCentralizer (projectedLie π y)

/-- Representatives exactly for contributing rational classes, with compatible
measures giving positive finite stabilizer covolumes and a convergent sum. -/
def HasSupportedOrbitSum {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (f : Additive (lieKernel G (Adeles k)) → ℂ)
    (s : ℂ) : Prop :=
  ∃ (I : Type u) (_ : Countable I) (r : I → Additive (lieKernel G k))
    (M : ∀ i, LieOrbitalMeasures (r i)),
    CoversLieOrbits f r ∧
    (∀ i, (∃ g : normOneSubgroup k G, conjugateValue g.val⁻¹ f (r i) ≠ 0) ∧
      HasToralCentralizer (r i) ∧ (M i).Converges f ∧
      0 < ((M i).rational Set.univ).toReal) ∧
    HasSum (fun i => (M i).term f) s

/-- Existence of both orbital sums with the same value. The two support
conditions may be imposed at different places. -/
def SupportedPoissonStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {n : ℕ} (c : Lie.FiniteCoordinates G n) (B : RationalGL k n), IsInvariantGram c B →
    ∀ (ψ : AddChar (Adeles k) ℂ), IsStandardAdditiveCharacter k ψ →
    ∀ f, IsLieSchwartz c f → HasEllipticProjection f →
      HasEllipticProjection (lieFourier c B ψ f) →
      let s := ∫ z, lieTheta f z ∂normOneRationalQuotientHaarMeasure k G
      HasSupportedOrbitSum f s ∧ HasSupportedOrbitSum (lieFourier c B ψ f) s

end Langlands.Endoscopy.LieGlobal
