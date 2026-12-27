import Langlands.Endoscopy.MW.SemiCentre
import Langlands.GroupScheme.GaloisPointRational

/-! # Galois action on the geometric twisted centre -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison
universe u

attribute [local instance] SplitPinning.towerAffine

namespace CentralFibre

/-- Twisted conjugation in left coordinates. -/
def adjustPoint {k : Type u} [Field k] {H : GroupScheme (Spec (CommRingCat.of k))}
    (β : H ≅ H) (v y : rationalPoints H) : rationalPoints H :=
  v * y * (rationalPoints.mapEquiv β v)⁻¹

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (p : SplitPinning (baseChanged F k G)) (α : G ≅ G)

/-- The conjugate pinning returns to `p` under the indicated inner correction. -/
def IsCorrection (σ : k ≃ₐ[F] k) (v : rationalPoints (baseChanged F k G)) : Prop :=
  SemiPin p p σ.toRingEquiv ((rationalConjugate F k G σ).trans (MulAut.conj v))

/-- The geometric twisted centre in the given pinning. -/
abbrev GeometricCentre := Centre p ((baseChange (baseMap F k)).mapIso α)

/-- The permutation at each field automorphism is represented using every
inner correction that returns its conjugate pinning to the original one. -/
def ActsOnCentre (A : (k ≃ₐ[F] k) →* Equiv.Perm (GeometricCentre p α)) : Prop :=
  ∀ σ v, IsCorrection p σ v →
    let β := (baseChange (baseMap F k)).mapIso α
    Represents p p β β (adjustPoint β v ∘ rationalConjugate F k G σ) (A σ)

end CentralFibre
open CentralFibre

/-- The corrected permutations form an action, with no choice of a compatible
family of correcting elements required. -/
def CentreGaloisStatement : Prop :=
  ∀ {F k : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (p : SplitPinning (baseChanged F k G)) (α : G ≅ G),
    (∀ σ : k ≃ₐ[F] k, ∃ v, IsCorrection p σ v) ∧
    (∀ (σ τ : k ≃ₐ[F] k) v w, IsCorrection p σ v → IsCorrection p τ w →
      IsCorrection p (σ * τ) (v * rationalConjugate F k G σ w)) ∧
    ∃! A : (k ≃ₐ[F] k) →* Equiv.Perm (GeometricCentre p α), ActsOnCentre p α A

end Langlands.Endoscopy.MW
