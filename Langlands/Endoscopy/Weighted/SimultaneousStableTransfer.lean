import Langlands.Endoscopy.Weighted.ComparisonFields
import Langlands.Endoscopy.Weighted.PairedLocalMeasures
import Langlands.Endoscopy.Weighted.PairedMatching

/-! # Simultaneous stable transfer for a nonstandard Levi pair -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Langlands.Ngo.Nonstandard
open scoped NNReal

universe a x y b z t g d u v w

/-- Over two fields of the same residue cardinality, simultaneous stable
comparison for the two unramified families on fixed induced diagrams. The
original measures need only be paired on the integral regular locus. -/
def SimultaneousStableTransferStatement {A : BasedDatum.{a,x,y}} {B : BasedDatum.{b,z,t}}
    {ψ : Isogeny A B} {Γ : Type g} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    (k : Type d) [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : UnramifiedQuotient F Γ)
    (L : Type v) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] : Prop :=
  LocalField.residueCardinality F = Nat.card k → LocalField.residueCardinality L = Nat.card k →
  pairedPrimeBound ψ < ringChar k →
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
        U.A = X.A → W.A = Y.A → U.Unramified → W.Unramified → X.Unramified → Y.Unramified →
        (∃ (m : U.MeasureSystem) (n : W.MeasureSystem) (μ : X.MeasureSystem) (ν : Y.MeasureSystem),
          (∀ p, PairedAt M (U.withMeasures m) (W.withMeasures n) p (j p)) ∧
          (∀ q, PairedAt M (X.withMeasures μ) (Y.withMeasures ν) q (j' q)) ∧
          (∀ p, (U.withMeasures m).ReducedAt p) ∧ (∀ r, (W.withMeasures n).ReducedAt r) ∧
          (∀ q, (X.withMeasures μ).ReducedAt q) ∧ (∀ s, (Y.withMeasures ν).ReducedAt s) ∧
          ∀ p q, RegularParameter.Matches R.first R.second p q →
            (U.withMeasures m).stable p = (X.withMeasures μ).stable q ∧
            (W.withMeasures n).stable (j p) = (Y.withMeasures ν).stable (j' q)) ∧
        ((∀ p : IntegralRegularParameter π ρ.first M.first, PairedAt M U W p.val (j p.val)) →
         (∀ q : IntegralRegularParameter R.other ρ.first M.first, PairedAt M X Y q.val (j' q.val)) →
         (∀ p q, RegularParameter.Matches R.first R.second p q →
           ∃ c : ℝ≥0, 0 < c ∧ X.stable q = (c : ℂ) * U.stable p ∧
             Y.stable (j' q) = (c : ℂ) * W.stable (j p)) ∧
         (PairedRegularIdentity M π j U.stable W.stable ↔
          PairedRegularIdentity M R.other j' X.stable Y.stable))

end Langlands.Endoscopy.Weighted
