import Langlands.Endoscopy.Weighted.PairedLaurentTransfer
import Langlands.Endoscopy.Weighted.InvariantLeviDirections
import Langlands.Endoscopy.Weighted.RegularDistributionTransfer

/-! # The regular Lie distribution identity from Laurent series -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard GeometricLie SimultaneousTransfer OrbitalGerm

universe a x y b z t g u w o d i f l
attribute [local instance] LocalField.Laurent.valuativeRel

/-- Stable orbital matching of tests on the ambient regular set gives the
map of distributions by transposition. The coefficient is computed in the
dual center coordinates of the given matching of simple coroots. -/
def LaurentDistributionTransferStatement {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {π : UnramifiedQuotient F Γ}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters A}
    (X : StableLieFamily M.levi₁ π e) (Y : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    {Ω : Type o} [Fintype Ω] (m : SimpleCorootMatching M Ω)
    (D : Tests.{d,i}) (E : Tests.{f,l}) (ι : RegularParameter π ρ.first M.first → D.Index)
    (κ : RegularParameter π ρ.second M.second → E.Index) : Prop :=
  let R := ComparisonFields.laurent π
  letI : Fact (ringChar (LocalField.ResidueField F)).Prime :=
    ⟨(ComparisonFields.laurent_char (LocalField.ResidueField F)).2⟩
  letI : CharP (LaurentSeries (LocalField.ResidueField F)) (ringChar (LocalField.ResidueField F)) :=
    (ComparisonFields.laurent_char (LocalField.ResidueField F)).1 ▸
      (inferInstance : CharP (LaurentSeries (LocalField.ResidueField F))
        (ringChar (LaurentSeries (LocalField.ResidueField F))))
  max (pairedPrimeBound ψ) (Nat.card Γ) < ringChar (LocalField.ResidueField F) →
  InvariantFrame ρ.first e → X.Unramified → Y.Unramified →
  StableLieFamily.ModelInputs X.A R.other e (ringChar (LocalField.ResidueField F)) →
  StableLieFamily.ModelInputs Y.A R.other (e.trans (realPush ψ)) (ringChar (LocalField.ResidueField F)) →
  WeightedFacetIndependenceStatement.{a,x,y,g,u,u,u,w} →
  WeightedFacetIndependenceStatement.{b,z,t,g,u,u,u,w} →
  OrdinaryKernelStatement.{u} → ToralIntegralStatement.{u} →
  (∀ (U : StableLieFamily M.levi₁ R.other e)
     (W : StableLieFamily M.levi₂ R.other (e.trans (realPush ψ))),
    U.A = X.A → W.A = Y.A → PairedLocalIdentity M U W (ringChar (LocalField.ResidueField F))) →
  Nonempty (matchedCenter m).Clearing ∧
  (∀ N : (matchedCenter m).Clearing, N.coefficient = ρ.coefficient M) ∧
  ∃ (h : ParameterUnits ψ (SeparableClosure F))
    (j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second),
    MapsRegularParameters M π h.1 j ∧
    (∃ (μ : X.MeasureSystem) (ν : Y.MeasureSystem),
      (∀ p, PairedAt M (X.withMeasures μ) (Y.withMeasures ν) p (j p)) ∧
      PairedRegularIdentity M π j (X.withMeasures μ).stable (Y.withMeasures ν).stable) ∧
    ((∀ r : D.Test, (∀ p, D.orbital (ι p) r = 0) → r ∈ D.kernel) →
     (∀ s : E.Test, (∀ q, E.orbital (κ q) s = 0) → s ∈ E.kernel) →
     (∀ r : D.Test, ∃ s : E.Test, ∀ p, D.orbital (ι p) r = E.orbital (κ (j p)) s) →
     (∀ s : E.Test, ∃ r : D.Test, ∀ p, D.orbital (ι p) r = E.orbital (κ (j p)) s) →
     ∃ T : E.Q ≃ₗ[ℂ] D.Q,
       (∀ p, T.toLinearMap.dualMap (D.eval (ι p)) = E.eval (κ (j p))) ∧
       (∀ T' : E.Q ≃ₗ[ℂ] D.Q,
          (∀ p, T'.toLinearMap.dualMap (D.eval (ι p)) = E.eval (κ (j p))) → T' = T) ∧
       ∀ U : Set (RegularParameter π ρ.first M.first),
         (regularSpan D (ι '' U)).map T.toLinearMap.dualMap = regularSpan E (κ '' (j '' U)) ∧
         ∀ (N : (matchedCenter m).Clearing) (S : Unramified.Form D) (S' : Unramified.Form E),
           (∀ p ∈ U, PairedAt M X Y p (j p)) →
           (∀ p ∈ U, S (D.eval (ι p)) = X.stable p) →
           (∀ p ∈ U, S' (E.eval (κ (j p))) = Y.stable (j p)) →
           ∀ δ ∈ regularSpan D (ι '' U), S δ = (N.coefficient : ℂ) * S' (T.toLinearMap.dualMap δ))

end Langlands.Endoscopy.Weighted
