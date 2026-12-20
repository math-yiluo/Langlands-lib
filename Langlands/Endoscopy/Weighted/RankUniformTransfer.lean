import Langlands.Endoscopy.Weighted.ComparisonFields
import Langlands.Endoscopy.Weighted.PairedLocalMeasures
import Langlands.Endoscopy.Weighted.PairedMatching
import Langlands.Endoscopy.Weighted.WeightedFacetIndependence

/-! # Paired reduction measures with a rank bound and local lattice compatibility -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Langlands.Ngo.Nonstandard
open scoped NNReal

universe a x y b z t g d u v w

/-- A common rescaling on the graph, imposed only where the original
measures are paired or the parameter lies outside the integral locus. -/
def PairedRescaling {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {π : UnramifiedQuotient F Γ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters A}
    (U : StableLieFamily M.levi₁ π e) (W : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
    (j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second)
    (m : U.MeasureSystem) (n : W.MeasureSystem) : Prop :=
  ∃ a : RegularParameter π ρ.first M.first → ℝ≥0, (∀ p, 0 < a p) ∧
    ∀ p, (p.Integral → PairedAt M U W p (j p)) →
      U.stable p = (a p : ℂ) * (U.withMeasures m).stable p ∧
      W.stable (j p) = (a p : ℂ) * (W.withMeasures n).stable (j p)

/-- Only the character ranks enter the large-prime condition. The lattice
condition at the given prime is retained. The facet hypothesis applies
only to the cross-field equality of the two reduced evaluations. -/
def RankUniformTransferStatement {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    (N : ℕ) (k : Type d) [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : UnramifiedQuotient F Γ)
    (L : Type v) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] : Prop :=
  LocalField.residueCardinality F = Nat.card k → LocalField.residueCardinality L = Nat.card k →
  Module.finrank ℤ A.X ≤ N → Module.finrank ℤ B.X ≤ N →
  2 < ringChar k → WaldspurgerGood N (ringChar k) → ψ.LatticeCompatible (ringChar k) →
  Nonempty (ComparisonFields k π L) ∧ ρ.GoodAt (ringChar k) ∧
  ∀ R : ComparisonFields k π L,
    ∃ (ht : ParameterUnits ψ (SeparableClosure F)) (ht' : ParameterUnits ψ (SeparableClosure L))
      (j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second)
      (j' : RegularParameter R.other ρ.first M.first ≃ RegularParameter R.other ρ.second M.second),
      MapsRegularParameters M π ht.1 j ∧ MapsRegularParameters M R.other ht'.1 j' ∧
      PairedMatching M R.first R.second j j' ∧
      ∀ {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        {e : V ≃ₗ[ℝ] RealCocharacters A}
        (U : StableLieFamily M.levi₁ π e) (W : StableLieFamily M.levi₂ π (e.trans (realPush ψ)))
        (X : StableLieFamily M.levi₁ R.other e) (Y : StableLieFamily M.levi₂ R.other (e.trans (realPush ψ))),
        ∃ (m : U.MeasureSystem) (n : W.MeasureSystem) (μ : X.MeasureSystem) (ν : Y.MeasureSystem),
          (∀ p, PairedAt M (U.withMeasures m) (W.withMeasures n) p (j p)) ∧
          (∀ q, PairedAt M (X.withMeasures μ) (Y.withMeasures ν) q (j' q)) ∧
          (∀ p, (U.withMeasures m).ReducedAt p) ∧ (∀ r, (W.withMeasures n).ReducedAt r) ∧
          (∀ q, (X.withMeasures μ).ReducedAt q) ∧ (∀ s, (Y.withMeasures ν).ReducedAt s) ∧
          PairedRescaling M U W j m n ∧ PairedRescaling M X Y j' μ ν ∧
          (U.A = X.A → W.A = Y.A → U.Unramified → W.Unramified → X.Unramified → Y.Unramified →
            WeightedFacetIndependenceStatement.{a,x,y,g,d,u,v,w} →
            WeightedFacetIndependenceStatement.{b,z,t,g,d,u,v,w} →
            ∀ p q, RegularParameter.Matches R.first R.second p q →
              (U.withMeasures m).stable p = (X.withMeasures μ).stable q ∧
              (W.withMeasures n).stable (j p) = (Y.withMeasures ν).stable (j' q))

end Langlands.Endoscopy.Weighted
