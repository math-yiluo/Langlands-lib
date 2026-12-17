import Langlands.Ngo.Support.GeometricTatePolarization
import Langlands.Ngo.Support.DeltaRegularity
import Langlands.AlgebraicGeometry.CondensedQbarPairing
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Specialization of affine dimension from étale-local polarizations -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.Geometry.Perverse
open scoped ENat

namespace Langlands.Ngo.Support

open CommGroupScheme AbelianScheme Langlands.AlgebraicGeometry

/-- The form `B` identifies with a polarization on the Tate space of the
geometric group `G` for a Chevalley quotient. -/
def RealizesTatePolarization {k : Type u} [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime]
    (G : CommGroupScheme (Spec (CommRingCat.of k)))
    {V : Type v} [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
    (B : LinearMap.BilinForm (PadicAlgCl ℓ) V) : Prop :=
  ∃ (A : AbelianScheme (Spec (CommRingCat.of k))) (q : G ⟶ A.toCommGroupScheme),
    IsGeometricChevalleyQuotient G A q ∧
      ∃ e : G.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] V,
        IsTatePolarizationAt ℓ A q (B.compl₁₂ e.toLinearMap e.toLinearMap)

/-- A single coefficient pairing whose geometric fibres realize polarized
Tate spaces of the geometric fibres of `H`. -/
def HasPolarizedTateFibers (ℓ : ℕ) [Fact ℓ.Prime] {T : Scheme.{u}}
    (H : CommGroupScheme T) : Prop :=
  ∃ (M : Modules ℓ T) (b : CondensedQbarPairing ℓ T M),
    IsAlternatingCoefficientPairing ℓ T M b ∧
      ∀ x : T, (ℓ : AlgebraicClosure (T.residueField x)) ≠ 0 ∧
        ∃ B : LinearMap.BilinForm (PadicAlgCl ℓ) ((fiber ℓ T x).obj M),
          IsGeometricFiberPairing ℓ T M b x B ∧
            RealizesTatePolarization ℓ ((CommGroupScheme.baseChange (GroupScheme.geometricPoint T x)).obj H) B

/-- Around each point choose an étale neighbourhood with Noetherian underlying
space and a pairing realizing polarizations on the neutral geometric fibres. -/
def HasEtaleLocalPolarizedTateFibers (ℓ : ℕ) [Fact ℓ.Prime] {S : Scheme.{u}}
    (P : CommGroupScheme S) : Prop :=
  ∀ s : S, ∃ (T : Scheme.{u}) (p : T ⟶ S) (t : T),
    Etale p ∧ p t = s ∧ TopologicalSpace.NoetherianSpace T ∧
      ∃ (H : CommGroupScheme T) (i : H ⟶ (CommGroupScheme.baseChange p).obj P),
        GroupScheme.IsRelativeIdentityComponent ((CommGroupScheme.baseChange p).obj P).toGrp (CommGroupScheme.groupHom i) ∧
          HasPolarizedTateFibers ℓ H

/-- In the presence of local polarized fibre realizations the affine dimension
increases weakly under specialization, giving the generic minimum formula
and the irreducible closed subset criterion for δ-regularity. -/
def AffineDimensionSpecializationStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (S : Scheme.{u}) (P : CommGroupScheme S) (d : ℕ),
    SmoothOfRelativeDimension d P.X.hom → HasEtaleLocalPolarizedTateFibers ℓ P →
      AffineDimensionSpecializes P ∧
      (∀ (Z : Set S) (s : S), IsGenericPoint s Z → ∀ δ : ℕ,
        HasMinimumAffineDimension P Z δ ↔ HasAffineDimensionAt P s δ) ∧
      (IsDeltaRegular P ↔ ∀ Z : Set S, IsClosed Z → IsIrreducible Z →
        ∀ δ : ℕ, HasMinimumAffineDimension P Z δ → (δ : ℕ∞) ≤ schemeCodim Z)

end Langlands.Ngo.Support
