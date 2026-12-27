import Langlands.Ngo.OrdinaryCosetMass
import Langlands.BruhatTits.IntegralModels.RelativeComponent

/-! # The action of the full local Picard quotient on Lie cosets -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.BruhatTits.IntegralModels
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Counting
universe u

/-- The component projection has finite kernel and respects the coefficient
operator. The neutral action factors through the full quotient with the same
permutation of the actual Lie cosets. -/
def FullPicardActionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {J : CommGroupScheme (Spec (.of F))} (D : RelativeComponentModelData ↥𝒪[F] F J.toGrp)
    (L : Type u) [Field L] [ValuativeRel L] [Algebra F L] [ValuativeExtension F L],
    ∃ π : PicardPoints D.neutral L →* PicardPoints D.full L,
      (∀ z, π (picardClass D.neutral L z) = picardClass D.full L z) ∧
      Function.Surjective π ∧ Finite π.ker ∧
      ∀ (ρ : L ≃ₐ[F] L) (hρ : ∀ z, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
          z ∈ Set.range (algebraMap ↥𝒪[L] L)),
        (∀ p, π (picardAut D.neutral L ρ hρ p) = picardAut D.full L ρ hρ (π p)) ∧
        ∀ (d : ReductiveLieOrbit J), IntegralConjugation d D.full L →
        ∀ A : CosetFibre d D.neutral L ρ hρ,
        ∃ a : MulAction (PicardPoints D.full L) (LieCosets d L),
          letI := A.action
          letI := a
          CosetLaws d D.full L ρ a A.frob ∧
          (∀ p m, A.frob (p • m) = picardAut D.full L ρ hρ p • A.frob m) ∧
          ∀ (p : PicardPoints D.neutral L) (m : LieCosets d L), p • m = π p • m

end Langlands.Ngo
