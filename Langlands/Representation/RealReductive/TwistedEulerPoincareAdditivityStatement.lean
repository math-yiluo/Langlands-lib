import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.HilbertOrthogonalQuotient
import Langlands.Representation.RealReductive.TwistedEulerPoincarePrincipleStatement

/-! # Twisted Euler–Poincaré numbers on a stable filtration -/

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false

universe u v w w₂

/-- Additivity for a closed subrepresentation stable under the twist, using the
canonical Harish-Chandra actions and the orthogonal model of the quotient. -/
def TwistedEulerPoincareAdditivityStatement
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (s : AlgebraInvolution ℝ 𝔸), (∀ a : 𝔸, s (R.dagger a) = R.dagger (s a)) →
  ∀ (θ : G →* G), (∀ g : G, R.toUnits (θ g) = (s.units (R.toUnits g))⁻¹) →
  ∀ (dθ : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra),
    (∀ X Y : R.lieAlgebra, (Y : 𝔸) = -s (X : 𝔸) →
      dθ ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] Y) →
  ∀ (F : HilbertRepresentation.{v, w₂} G), FiniteDimensional ℂ F.Space →
  ∀ (ρF : Representation ℂ R.maximalCompact (harishChandraSpace R F.toFrechet))
    (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R F.toFrechet)),
    IsHarishChandraModuleOf R F.toFrechet ρF dF →
  ∀ (θF : F.Space →L[ℂ] F.Space), (∀ g : G, θF ∘L F.action g = F.action (θ g) ∘L θF) →
    θF ∘L θF = ContinuousLinearMap.id ℂ F.Space →
  ∀ (θFK : harishChandraSpace R F.toFrechet →ₗ[ℂ] harishChandraSpace R F.toFrechet),
    (∀ x, (θFK x : F.toFrechet.Space) = θF (x : F.toFrechet.Space)) →
  let finite (A : HilbertRepresentation.{v, w} G) :=
    (GKModule.ofRepresentation A.toFrechet (harishChandraKAction R _) (harishChandraLieAction R _)
      (isHarishChandraModuleOf_harishChandra R _)).HasFiniteLength
  let HC (A : HilbertRepresentation.{v, w} G) := ↥(harishChandraSpace R A.toFrechet)
  let ep (A : HilbertRepresentation.{v, w} G) (T : Module.End ℂ (HC A)) :=
    R.HasTwistedEulerPoincare (harishChandraKAction R A.toFrechet)
      (harishChandraLieAction R A.toFrechet) ρF dF dθ (TensorProduct.map T θFK)
  ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact → finite V →
  ∀ (I : V.Space →L[ℂ] V.Space), (∀ g x, I (V.action g x) = V.action (θ g) (I x)) →
    Function.Involutive I →
  ∀ (S : Submodule ℂ V.Space) [CompleteSpace S]
    (hS : ∀ g x, x ∈ S → V.action g x ∈ S), (∀ x, x ∈ S → I x ∈ S) →
  let P := V.invariantSubspace S hS
  let Q := V.orthogonalQuotient S hS
  finite P → finite Q →
  ∀ (IK : Module.End ℂ (HC V)) (IP : Module.End ℂ (HC P)) (IQ : Module.End ℂ (HC Q)),
    (∀ x, (IK x).val = I x.val) →
    (∀ x, (IP x).val = orthogonalCompression S I x.val) →
    (∀ x, (IQ x).val = orthogonalCompression Sᗮ I x.val) →
    ∃ a b : ℂ, ep P IP a ∧ ep Q IQ b ∧ ep V IK (a + b)

end Langlands.RealReductive
