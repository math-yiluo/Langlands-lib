import Langlands.Endoscopy.Weighted.PairedAtTransfer
import Langlands.Endoscopy.Weighted.PairedLocalMeasures

/-! # From the equal-characteristic paired identity to a second field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Langlands.Ngo.Nonstandard GeometricLie

universe a x y b z t g d u v w

/-- Construct the regular graphs and measure systems before imposing the local
comparison hypotheses or the equal-characteristic identity. -/
def EqualCharPairedTransferStatement {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {k : Type d} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Fact (ringChar k).Prime] [CharP F (ringChar k)]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A}
    (U : StableLieFamily M.levi₁ π e) (W : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    (U' : StableLieFamily M.levi₁ π' e) (W' : StableLieFamily M.levi₂ π' (e.trans (realPush ψ))) : Prop :=
  pairedPrimeBound ψ < ringChar k →
  ρ.GoodAt (ringChar k) ∧
  ∃ (ht : ParameterUnits ψ (SeparableClosure F)) (ht' : ParameterUnits ψ (SeparableClosure L))
    (j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second)
    (j' : RegularParameter π' ρ.first M.first ≃ RegularParameter π' ρ.second M.second)
    (m : U.MeasureSystem) (n : W.MeasureSystem) (m' : U'.MeasureSystem) (n' : W'.MeasureSystem),
    MapsRegularParameters M π ht.1 j ∧ MapsRegularParameters M π' ht'.1 j' ∧
    PairedMatching M P Q j j' ∧
    (∀ p, PairedAt M (U.withMeasures m) (W.withMeasures n) p (j p)) ∧
    (∀ q, PairedAt M (U'.withMeasures m') (W'.withMeasures n') q (j' q)) ∧
    (∀ p, (U.withMeasures m).ReducedAt p) ∧ (∀ r, (W.withMeasures n).ReducedAt r) ∧
    (∀ q, (U'.withMeasures m').ReducedAt q) ∧ (∀ s, (W'.withMeasures n').ReducedAt s) ∧
    (U.A = U'.A → W.A = W'.A → U.Unramified → W.Unramified → U'.Unramified → W'.Unramified →
      WeightedFacetIndependenceStatement.{a,x,y,g,d,u,v,w} →
      WeightedFacetIndependenceStatement.{b,z,t,g,d,u,v,w} →
      OrdinaryKernelStatement.{u} → OrdinaryKernelStatement.{v} →
      ToralIntegralStatement.{u} → ToralIntegralStatement.{v} →
      (∀ p q, RegularParameter.Matches P Q p q →
        (U.withMeasures m).stable p = (U'.withMeasures m').stable q ∧
        (W.withMeasures n).stable (j p) = (W'.withMeasures n').stable (j' q)) ∧
      (InvariantFrame ρ.first e → PairedLocalIdentity M (U.withMeasures m) (W.withMeasures n)
          (ringChar k) →
        PairedRegularIdentity M π' j' (U'.withMeasures m').stable (W'.withMeasures n').stable ∧
        ∀ q s, PairedAt M U' W' q s → U'.stable q = (ρ.coefficient M : ℂ) * W'.stable s))

end Langlands.Endoscopy.Weighted
