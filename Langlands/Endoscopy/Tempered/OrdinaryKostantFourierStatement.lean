import Langlands.Endoscopy.LieTrace.ComparisonReduction
import Langlands.Endoscopy.Tempered.WeilData

/-! # Fourier normalization at the distinguished index of a transfer row -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis LieKernel LieTrace
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

/-- For identifications of the two kernel phases with the same Weil data as
in the Whittaker coefficient, the Fourier ratio is the inverse of this
coefficient, including the change-of-splitting sign. -/
def OrdinaryKostantFourierStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {K : Type} [Field K] [Algebra F K]
    {M H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType M.X.hom] [LocallyOfFiniteType H.X.hom]
    {D : OrdinaryData M H} (r : OrdinaryRow K D) (i₀ : Fin r.X.n)
    {ψ : UnitaryAdditiveCharacter F} (P : Kernel M ψ) (Q : Kernel H ψ)
    {V V' : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [TopologicalSpace V] [IsModuleTopology F V]
    [AddCommGroup V'] [Module F V'] [FiniteDimensional F V']
    [TopologicalSpace V'] [IsModuleTopology F V']
    {β : LinearMap.BilinForm F V} {β' : LinearMap.BilinForm F V'}
    (L : WeilData ψ β β') (A : V ≃ₜ+ Space M) (A' : V' ≃ₜ+ Space H),
    (∀ x, β x x = P.pairing.form (A x) (A x)) →
    (∀ x, β' x x = Q.pairing.form (A' x) (A' x)) →
    L.Kottwitz → D.Δ r.y (r.X.point i₀) = normalizedNilpotentFactor L.Δw L.Δopp 1 →
    let δ := D.Δ r.y (r.X.point i₀)
    let ε := (L.εT ψ : ℂ) / (L.εT' ψ : ℂ)
    P.gamma / Q.gamma = fourierTransferFactor ψ β β' ∧
    δ = ε * ((L.extra : ℤ) : ℂ) ∧ P.gamma / Q.gamma * δ = 1 ∧
    P.gamma / Q.gamma = δ⁻¹ ∧
    (P.gamma / Q.gamma = ε⁻¹ ↔ L.extra = 1)

end Langlands.Endoscopy.Tempered
