import Langlands.Endoscopy.Tempered.WeilTransferStatement

/-! # The local forms and splitting identities at a transfer datum -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis LocalClassField Theta

/-- Synchronized quadratic forms for one pair of Lie algebras and the two
splitting comparisons. The two Kottwitz identities are recorded separately. -/
structure WeilData {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {V V' : Type}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
    [IsModuleTopology F V]
    [AddCommGroup V'] [Module F V'] [FiniteDimensional F V'] [TopologicalSpace V']
    [IsModuleTopology F V']
    (β : LinearMap.BilinForm F V) (β' : LinearMap.BilinForm F V') where
  S : Type
  [addS : AddCommGroup S]
  [moduleS : Module F S]
  [finiteS : FiniteDimensional F S]
  [topS : TopologicalSpace S]
  [moduleTopS : IsModuleTopology F S]
  R : Type
  [addR : AddCommGroup R]
  [moduleR : Module F R]
  [finiteR : FiniteDimensional F R]
  [topR : TopologicalSpace R]
  [moduleTopR : IsModuleTopology F R]
  R' : Type
  [addR' : AddCommGroup R']
  [moduleR' : Module F R']
  [finiteR' : FiniteDimensional F R']
  [topR' : TopologicalSpace R']
  [moduleTopR' : IsModuleTopology F R']
  qS : QuadraticForm F S
  q : QuadraticForm F R
  q' : QuadraticForm F R'
  Q : QuadraticForm F R
  Q' : QuadraticForm F R'
  e : V ≃ₜ+ S × R
  e' : V' ≃ₜ+ S × R'
  common : ℤˣ
  extra : ℤˣ
  εS : UnitaryAdditiveCharacter F → ℂˣ
  εT : UnitaryAdditiveCharacter F → ℂˣ
  εT' : UnitaryAdditiveCharacter F → ℂˣ
  Δw : ℂ
  Δs : ℂ
  Δopp : ℂ
  nonsingular : qS.polarBilin.SeparatingLeft
  decomp : ∀ x, β x x / 2 = qS (e x).1 + q (e x).2
  decomp' : ∀ x, β' x x / 2 = qS (e' x).1 + q' (e' x).2
  rescale : RootRescaling (fun x => ψ.complex (Q x)) (fun x => ψ.complex (q x)) (common * extra)
  rescale' : RootRescaling (fun x => ψ.complex (Q' x)) (fun x => ψ.complex (q' x)) common
  related : Δopp ≠ 0
  whittaker : Δw = (εT ψ : ℂ) / (εT' ψ : ℂ) * Δs
  opposite : Δs = ((extra : ℤ) : ℂ) * Δopp

namespace WeilData

attribute [instance] addS moduleS finiteS topS moduleTopS addR moduleR finiteR topR moduleTopR
  addR' moduleR' finiteR' topR' moduleTopR'

/-- Kottwitz's comparison for the two root spaces, with a common numerator
because the maximal tori are related. -/
def Kottwitz {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ψ : UnitaryAdditiveCharacter F}
    {V V' : Type}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
    [IsModuleTopology F V]
    [AddCommGroup V'] [Module F V'] [FiniteDimensional F V'] [TopologicalSpace V']
    [IsModuleTopology F V']
    {β : LinearMap.BilinForm F V} {β' : LinearMap.BilinForm F V'}
    (D : WeilData ψ β β') : Prop :=
  weilIndex (fun x => ψ.complex (D.Q x)) = (D.εS ψ : ℂ) / (D.εT ψ : ℂ) ∧
  weilIndex (fun x => ψ.complex (D.Q' x)) = (D.εS ψ : ℂ) / (D.εT' ψ : ℂ)

end WeilData
end Langlands.Endoscopy.Tempered
