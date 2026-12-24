import Langlands.Endoscopy.Archimedean.LiftInduction
import Langlands.Representation.RealReductive.VoganUnitaryShift

/-! # Strong limits of unitary changes of parabolic -/

noncomputable section
open Langlands.RealReductive Filter Topology

namespace Langlands.Endoscopy.Archimedean.Induction

universe d u w

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Unitary equivalence with specified source and target representations. -/
def Intertwines (π ρ : HilbertRepresentation.{u,w} G) (J : π.Space ≃ₗᵢ[ℂ] ρ.Space) : Prop :=
  ∀ g x, J (π.action g x) = ρ.action g (J x)

variable (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup)
  (ν : P.ComplexDual) (Q : ParabolicPair R) (τ : HilbertRepresentation.{u,w} Q.zeroLeviSubgroup)
  (η : Q.ComplexDual)

/-- Displace the exponent by the restriction of `itξ` to the split Lie algebra. -/
def shiftExponent (ξ : Module.Dual ℝ 𝔸) (t : ℝ) : P.ComplexDual :=
  ν + (t * Complex.I) • ParabolicPair.ComplexDual.ofReal P (ξ.comp P.splitPart.subtype)

/-- Some imaginary line has irreducible unitary induction arbitrarily close
to the given exponent, allowing the exponent itself. -/
def HasIrreducibleLine : Prop :=
  ∃ ξ : Module.Dual ℝ 𝔸, ∃ᶠ t : ℝ in 𝓝 0,
    (P.normalizedInduction σ (shiftExponent P ν ξ t)).IsUnitary ∧
    (P.normalizedInduction σ (shiftExponent P ν ξ t)).IsIrreducible

/-- Intertwining at the actual exponent and strong specialization of unitary
intertwiners along every simultaneous imaginary line. The compact picture
identifies the spaces separately on the two sides. -/
def IsLimitIntertwiner (J : (P.normalizedInduction σ ν).Space ≃ₗᵢ[ℂ]
    (Q.normalizedInduction τ η).Space) : Prop :=
  Intertwines (P.normalizedInduction σ ν) (Q.normalizedInduction τ η) J ∧
  ∀ ξ : Module.Dual ℝ 𝔸, ∃ U : ∀ t : ℝ,
    (P.normalizedInduction σ (shiftExponent P ν ξ t)).Space ≃ₗᵢ[ℂ]
      (Q.normalizedInduction τ (shiftExponent Q η ξ t)).Space,
    (∀ t, Intertwines (P.normalizedInduction σ (shiftExponent P ν ξ t))
      (Q.normalizedInduction τ (shiftExponent Q η ξ t)) (U t)) ∧
    ∀ x, Tendsto (fun t => (Q.compactParameterChange τ η (shiftExponent Q η ξ t)).symm
      (U t (P.compactParameterChange σ ν (shiftExponent P ν ξ t) x))) (𝓝 0) (𝓝 (J x))

/-- The strong specialization criterion is closed under the groupoid operations
and phase. At a source admitting an irreducible line it determines a unitary
operator up to a single phase even at reducibility points. -/
def InductionLimitStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G}
    (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    IsLimitIntertwiner P σ ν P σ ν (LinearIsometryEquiv.refl ℂ _) ∧
    ∀ (Q : ParabolicPair R) (τ : HilbertRepresentation.{u,w} Q.zeroLeviSubgroup) (η : Q.ComplexDual)
      (J : (P.normalizedInduction σ ν).Space ≃ₗᵢ[ℂ] (Q.normalizedInduction τ η).Space),
      IsLimitIntertwiner P σ ν Q τ η J →
      IsLimitIntertwiner Q τ η P σ ν J.symm ∧
      (∀ z : Circle, IsLimitIntertwiner P σ ν Q τ η (J.trans (NormalizerLift.rotation z))) ∧
      (∀ (S : ParabolicPair R) (δ : HilbertRepresentation.{u,w} S.zeroLeviSubgroup)
        (μ : S.ComplexDual)
        (K : (Q.normalizedInduction τ η).Space ≃ₗᵢ[ℂ] (S.normalizedInduction δ μ).Space),
        IsLimitIntertwiner Q τ η S δ μ K → IsLimitIntertwiner P σ ν S δ μ (J.trans K)) ∧
      (HasIrreducibleLine P σ ν → ∀ K, IsLimitIntertwiner P σ ν Q τ η K →
        ∃ z : Circle, ∀ x, K x = (z : ℂ) • J x)

end Langlands.Endoscopy.Archimedean.Induction
