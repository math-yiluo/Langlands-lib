import Langlands.Ngo.Support.GeometricTateSpecialization
import Langlands.AlgebraicGeometry.CondensedQbarGalois
import Langlands.GroupScheme.Reductive.Basic

/-! # The abelian Tate summand over a strictly henselian base -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

open CommGroupScheme AbelianScheme Langlands.AlgebraicGeometry

/-- Descend the action to the abelian quotient. The image of every homological lift
is a trivial direct summand for this action. -/
def HasFixedSplitTateImage {F Γ V W A B : Type*} [Field F] [Group Γ]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    (q : V →ₗ[F] A) (r : W →ₗ[F] B) (σ : V →ₗ[F] W) (ρ : Γ → Module.End F W) : Prop :=
  (∃ β : A →ₗ[F] V, q.comp β = LinearMap.id) ∧
  (∃! τ : Representation F Γ B, ∀ g x, r (ρ g x) = τ g (r x)) ∧
  ∀ τ : Representation F Γ B, (∀ g x, r (ρ g x) = τ g (r x)) →
    ∀ β : A →ₗ[F] V, q.comp β = LinearMap.id →
      let i := (r.comp σ).comp β
      Function.Injective i ∧ (∀ g x, τ g (i x) = i x) ∧
        ∃ U : Submodule F B, IsCompl (LinearMap.range i) U ∧ ∀ g x, x ∈ U → τ g x ∈ U

/-- Compare the polarized Tate spaces of a smooth group with geometrically connected
fibres at `t` and `s`, using the same coefficient module and pairing. -/
def SplitsAbelianTateFibers (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) (s t : X)
    (α : fiber ℓ X t ⟶ fiber ℓ X s) : Prop :=
  ∀ (P : CommGroupScheme X) (d : ℕ), SmoothOfRelativeDimension d P.X.hom →
    GeometricallyConnected P.X.hom →
    (ℓ : AlgebraicClosure (X.residueField t)) ≠ 0 →
    (ℓ : AlgebraicClosure (X.residueField s)) ≠ 0 →
    let G := (CommGroupScheme.baseChange (GroupScheme.geometricPoint X t)).obj P
    let H := (CommGroupScheme.baseChange (GroupScheme.geometricPoint X s)).obj P
    ∀ (A : AbelianScheme (Spec (.of (AlgebraicClosure (X.residueField t)))))
      (q : G ⟶ A.toCommGroupScheme)
      (D : AbelianScheme (Spec (.of (AlgebraicClosure (X.residueField s)))))
      (r : H ⟶ D.toCommGroupScheme),
      IsGeometricChevalleyQuotient G A q → IsGeometricChevalleyQuotient H D r →
    ∀ (M : Modules ℓ X) (b : CondensedQbarPairing ℓ X M), IsAlternatingCoefficientPairing ℓ X M b →
    ∀ B C, IsGeometricFiberPairing ℓ X M b t B → IsGeometricFiberPairing ℓ X M b s C →
    ∀ (e : G.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] (fiber ℓ X t).obj M)
      (e' : H.TateSpace ℓ ≃ₗ[PadicAlgCl ℓ] (fiber ℓ X s).obj M),
      IsTatePolarizationAt ℓ A q (B.compl₁₂ e.toLinearMap e.toLinearMap) →
      IsTatePolarizationAt ℓ D r (C.compl₁₂ e'.toLinearMap e'.toLinearMap) →
    ∀ ρ, IsCondensedQbarGaloisAction ℓ X s M ρ →
      HasFixedSplitTateImage (tateSpaceMap ℓ q) (tateSpaceMap ℓ r)
        (e'.symm.toLinearMap.comp ((α.app M).hom.comp e.toLinearMap))
        (fun g => e'.symm.conj (ρ g))

/-- Specialization by sections gives the Galois-stable splitting for all choices of
polarized fibre identifications and homological lifts. -/
def StrictLocalTateSplittingStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
    [TopologicalSpace.NoetherianSpace (Spec (.of R))] (s : Spec (.of R)),
    let X := Spec (.of R)
    let t := closedPoint R
    ∃ (f : residueProEtalePoint X s ⟶ residueProEtalePoint X t)
      (α : fiber ℓ X t ⟶ fiber ℓ X s), IsSectionSpecialization X s t f ∧
        TransportsGeometricGerms ℓ X s t f α ∧ SplitsAbelianTateFibers ℓ X s t α

end Langlands.Ngo.Support
