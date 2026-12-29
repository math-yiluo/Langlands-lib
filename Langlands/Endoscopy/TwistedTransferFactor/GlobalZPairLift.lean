import Langlands.Automorphic.AssociatedFactorStatement
import Langlands.ClassFieldTheory.Global.AbsoluteWeilGroup
import Langlands.Endoscopy.TwistedTransferFactor.ZCentreLattice
import Langlands.Endoscopy.TwistedTransferFactor.ZPairInduction

/-! # Cohomological lifting for the global auxiliary torus -/

namespace Langlands.Endoscopy.TwistedTransferFactor

open ClassFieldTheory.Global CentreLattice

attribute [local instance] evaluationTopology

/-- Surjectivity on continuous first cohomology for the coinduced presentation
of the auxiliary quotient in the global case of KS Lemma 2.2.A. The Galois
projection on `W` is transported along `e`. -/
def GlobalZPairLiftStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (c : FundamentalClass.ClassFamily.{0}),
    RelativeWeilGroup.IsArithmeticClassFamily c →
    ∀ (h : FundamentalClass.Restriction c) (S : WeilMapSystem c F (AlgebraicClosure F) h)
      {W : Type*} [Group W] [TopologicalSpace W] (e : W ≃ₜ* S.WeilGroup)
      {Γ : Type} [Group Γ] [TopologicalSpace Γ] [Finite Γ] [DiscreteTopology Γ]
      (σ : W →* Γ), Continuous σ → Function.Surjective σ →
      (∃ τ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →ₜ* Γ,
        ∀ w, σ w = τ (S.toGalois (e w))) →
      ∀ (M : Type) [AddCommGroup M] [Module.Finite ℤ M] [Module.Free ℤ M]
        [MulDistribMulAction Γ (Points M)] [ContinuousSMul Γ (Points M)],
        (∀ γ : Γ, ∃ a : M ≃+ M, ∀ x : Points M,
          γ • x = x.comp a.toAddMonoidHom.toMultiplicative) →
        InducedCentre.HasLift σ (Points M)

end Langlands.Endoscopy.TwistedTransferFactor
