import Langlands.Shimura.PEL.HarrisTaylorCMDvrInitialPolarization
import Langlands.AbelianScheme.PolarizedFiniteLevel.CMActionAverage
import Langlands.AbelianScheme.PolarizedFiniteLevel.Degree

/-! # One degree for an integral multiple of a CM average -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.InitialPolarization

/-- An actual isogeny of constant degree representing a positive rational
multiple of the average for a specified action and trace basis. -/
def IsAverageModel {S : Scheme.{0}} [QuasiSeparatedSpace S] {X : AbelianScheme S}
    {P : Prerequisites.{0}} (J : InitialPolarization P X)
    {M : Type} [Field M] [NumberField M] [IsCMField M] (ρ : M →ₐ[ℚ] End0 X) (H : CMTraceBasis M)
    (q : ℚ) (N : ℕ) (f : X ⟶ J.W.dual P) : Prop :=
  0 < q ∧ 0 < N ∧ homToHom0 f = q • J.W.cmAverage P ρ.toRingHom (homToHom0 J.lam) H ∧
    IsIsogeny f ∧ HasConstantDegree (hom f) N

/-- One integral multiple works over the entire connected base. -/
def AverageDegreeStatement : Prop :=
  ∀ {S : Scheme.{0}} [QuasiSeparatedSpace S] [IsLocallyNoetherian S] [ConnectedSpace S]
    {X : AbelianScheme S} {P : Prerequisites.{0}} (J : InitialPolarization P X)
    {M : Type} [Field M] [NumberField M] [IsCMField M] (ρ : M →ₐ[ℚ] End0 X) (H : CMTraceBasis M),
    ∃ (n N : ℕ) (f : X ⟶ J.W.dual P), J.IsAverageModel ρ H (n : ℚ) N f

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.InitialPolarization
