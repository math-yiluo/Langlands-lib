import Langlands.Ngo.Nonstandard.NeutralDescent
import Langlands.Ngo.Counting.CompletedKernels

/-! # Picard products over the fixed fields of Frobenius powers -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Endoscopy.Nonstandard Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Counting IntegralModel ToralTwist
universe u v i j y z

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace ReductiveLieOrbit.PicardData
attribute [local instance] fieldΩ valuationΩ algebraΩ extensionΩ actionM PicardPowers.groupC

variable {J : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine J.X.left]
  {d : ReductiveLieOrbit J} {𝓙 : IntegralModel ↥𝒪[F] F J.toGrp}
  (P : PicardData d 𝓙) (D : BoundedTorusModel J)

attribute [local instance] picardCommGroup
attribute [local instance] neutralPicardGroup

variable [GeometricallyConnected 𝓙.group.X.hom] (h : 𝓙.IsSmooth)
  (hper : PeriodicDescent 𝓙 P.Ω P.ρ)
  (finite : ∀ n : ℕ, 0 < n → GroupoidCardinality.IsFinite
    (TwistedGroupoid (picardAut 𝓙 P.Ω P.ρ P.hρ ^ n) (P.τ ^ n) (picardPow_smul (picardAut 𝓙 P.Ω P.ρ P.hρ) P.τ P.compatM n)))

/-- Construct the extensions using the integral Lang equations and the fixed field
of the coefficient automorphism to supply the finite fixed kernels. -/
def periodicExtensions := P.neutralExtensions D h hper.1
  (PeriodicDescent.neutral_finite 𝓙 h D P.hρ hper) finite

theorem periodicExtensions_hasNeutralKernel :
    (P.periodicExtensions D h hper finite).HasNeutralKernel D :=
  P.neutralExtensions_hasNeutralKernel D h hper.1 _ finite

variable {P} (A : P.Extensions)

omit [GeometricallyConnected 𝓙.group.X.hom] in
include hper in
/-- For any presentation with the neutral kernel, compute the product at degree
`n` using the relative index of integral subgroups over its fixed field. -/
theorem Extensions.mass_eq_index_mul_stableCard (ha : A.HasNeutralKernel D)
    (n : ℕ) (hn : 0 < n) (E : Type u) [Field E] [Algebra F E] [Algebra E P.Ω]
    [IsScalarTower F E P.Ω] [ValuativeRel E] [ValuativeExtension F E] [ValuativeExtension E P.Ω]
    (hE : ∀ z, (P.ρ ^ n) z = z ↔ z ∈ Set.range (algebraMap E P.Ω)) :
    A.powers.mass n hn =
      (((𝓙.baseChangeValued E).integralPoints.relIndex
        (D.neutral.baseChangeValued E).integralPoints : ℕ) : ℂ) * stableCard (A.powers.finite n hn) := by
  rw [periodicKernel_index 𝓙 D.neutral P.Ω P.ρ P.hρ n E hE (hper.2 n hn) A.powers.q ha]
  rfl

end ReductiveLieOrbit.PicardData
end Langlands.Ngo.Nonstandard
