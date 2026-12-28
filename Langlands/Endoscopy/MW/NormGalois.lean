import Langlands.Endoscopy.MW.NormCentre
import Langlands.Endoscopy.MW.SpaceNorm
import Langlands.Endoscopy.MW.EndoscopicFixed

/-! # Descent of geometric matching on the endoscopic twisted space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer RootCentre CentralFibre
universe u

attribute [local instance] SplitPinning.towerAffine

namespace SpaceNorm
variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {β : baseChanged F k H ≅ baseChanged F k H}
  (N : NormChart ((baseChange (baseMap F k)).mapIso α) β) (S : EndoscopicSpace N.P α H)

/-- Transport of the torus map with a correction to the source pinning
followed by an inner correction fixing its twisted origin. -/
def GaloisSquare (σ : k ≃ₐ[F] k) : Prop :=
  ∃ (v w : SpaceGroup k G) (y : SpaceGroup k H), IsCorrection N.P σ v ∧
    (rationalTwist ((baseChange (baseMap F k)).mapIso α)).conj w N.e = N.e ∧
    ∀ t, ∃ s,
      rationalConjugate F k G σ (N.sourceT t) = (w * v)⁻¹ * N.sourceT s * (w * v) ∧
      rationalConjugate F k H σ (N.targetT (N.ξPoints t)) = y⁻¹ * N.targetT (N.ξPoints s) * y

/-- The geometric image transforms under the actual action on the contracted product. -/
def Equivariant : Prop :=
  ∀ σ b, rationalConjugate F k G σ '' image N S b = image N S (S.descent σ b)

end SpaceNorm
open SpaceNorm

/-- Geometric class descent, with no rational origin condition on the target.
Under the integral root hypothesis the chart gives the full induced point model. -/
def NormGaloisStatement : Prop :=
  ∀ {F k : Type u} [Field F] [Field k] [Algebra F k] [CharZero k] [IsAlgClosed k]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom H.X.hom]
    (α : G ≅ G) (β : baseChanged F k H ≅ baseChanged F k H)
    (N : NormChart ((baseChange (baseMap F k)).mapIso α) β),
    (∀ σ, GaloisSquare N σ) →
    (∀ (S : EndoscopicSpace N.P α H) {ξ}, S.IsInduced ξ → Equivariant N S) ∧
    (PullsRoots N.P N.Q (CommGroupScheme.groupHom N.ξ) →
    ∃ (ξ : Subgroup.center (SpaceGroup k G) →* Subgroup.center (SpaceGroup k H))
      (S : EndoscopicSpace N.P α H) (φ : SpaceGroup k H ≃ S.Points),
      Restriction N.P N.Q (CommGroupScheme.groupHom N.ξ) ξ ∧ S.IsInduced ξ ∧
      Independent N S ∧ Coordinates N S φ ∧ (N.WeylCompatibility → ClassMap N S φ) ∧
      Equivariant N S ∧ (∀ [IsGalois F k], Nonempty S.Fixed ↔ ∃ T, S.Restricts T))

end Langlands.Endoscopy.MW
