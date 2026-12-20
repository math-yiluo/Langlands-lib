import Langlands.Endoscopy.Weighted.PairedLocal
import Langlands.Endoscopy.Weighted.PairedMatching
import Langlands.Endoscopy.Weighted.WeightedFacetIndependence

/-! # Transfer of two local stable Lie values with paired measures -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Langlands.Ngo.Nonstandard GeometricLie
open scoped NNReal

universe a x y b z t g d u v w

/-- The two supplied measure systems in each field need only be paired at
one parameter. The same positive scalar compares both stable values. -/
def PairedAtTransferStatement {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {k : Type d} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A}
    (U : StableLieFamily M.levi₁ π e) (W : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    (U' : StableLieFamily M.levi₁ π' e) (W' : StableLieFamily M.levi₂ π' (e.trans (realPush ψ))) : Prop :=
  pairedPrimeBound ψ < ringChar k →
  ∀ p r q s, PairedAt M U W p r → PairedAt M U' W' q s → RegularParameter.Matches P Q p q →
    RegularParameter.Matches P Q r s ∧ (p.Integral ↔ q.Integral) ∧
    (U.A = U'.A → W.A = W'.A → U.Unramified → W.Unramified → U'.Unramified → W'.Unramified →
      WeightedFacetIndependenceStatement.{a,x,y,g,d,u,v,w} →
      WeightedFacetIndependenceStatement.{b,z,t,g,d,u,v,w} →
      OrdinaryKernelStatement.{u} → OrdinaryKernelStatement.{v} →
      ToralIntegralStatement.{u} → ToralIntegralStatement.{v} →
      (∃ a : ℝ≥0, 0 < a ∧ U'.stable q = (a : ℂ) * U.stable p ∧
        W'.stable s = (a : ℂ) * W.stable r) ∧
      ∀ C : ℂ, U.stable p = C * W.stable r ↔ U'.stable q = C * W'.stable s)

end Langlands.Endoscopy.Weighted
