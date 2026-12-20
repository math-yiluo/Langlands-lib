import Langlands.Endoscopy.Weighted.CompactLieDescent
import Langlands.Endoscopy.Weighted.PairedLaurentTransfer

/-! # The paired Laurent series comparison in compact twisted descent -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection GeometricLie RootInduction ValuativeRel

universe t u v w a b i j k r
attribute [local instance] LocalField.Laurent.valuativeRel

/-- Identify an evaluation with a local family at one argument through
its ordinary class sums and the matching of the two subtraction towers. -/
def LieEvaluation.PresentsLocal {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (L : LieEvaluation.{t,a,b,i,j,k} F)
    {Γ : Type} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {D : BasedDatum.{0,0,0}} {σ : Γ →* D.datum.Aut} {S : Set D.I} {h : IsLevi D σ S}
    {V : Type r} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D}
    (X : StableLieFamily h π e) (q : RegularParameter π σ S) : Prop :=
  L.Presents (trivial h).tower (fun n => (X.data q n).value (X.measures q n) (fun _ => 1)) (full h)

/-- Geometric hypotheses at one common index. The original measures need
only be paired at integral arguments. -/
def CompactLieData.LaurentAt {E : Type t} [Field E] [ValuativeRel E] {U : ModelField E} {p : ℕ}
    (P : CompactLieData.{t,u,v,w,a,b,i,j,k} U p) (x : P.X.Common) : Prop :=
  let I := P.pair x
  let R := ComparisonFields.laurent P.π
  letI : Fact (ringChar (LocalField.ResidueField U.F)).Prime :=
    ⟨(ComparisonFields.laurent_char (LocalField.ResidueField U.F)).2⟩
  letI : CharP (LaurentSeries (LocalField.ResidueField U.F)) (ringChar (LocalField.ResidueField U.F)) :=
    (ComparisonFields.laurent_char (LocalField.ResidueField U.F)).1 ▸
      (inferInstance : CharP (LaurentSeries (LocalField.ResidueField U.F))
        (ringChar (LaurentSeries (LocalField.ResidueField U.F))))
  ∃ (V : Type r) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (e : V ≃ₗ[ℝ] RealCocharacters I.first)
    (X : StableLieFamily I.M.levi₁ P.π e) (Y : StableLieFamily I.M.levi₂ P.π (e.trans (realPush I.ψ))),
    LeviDirections I.ρ.first I.M.first ∧ InvariantFrame I.ρ.first e ∧ X.Unramified ∧ Y.Unramified ∧
    StableLieFamily.ModelInputs X.A R.other e (ringChar (LocalField.ResidueField U.F)) ∧
    StableLieFamily.ModelInputs Y.A R.other (e.trans (realPush I.ψ)) (ringChar (LocalField.ResidueField U.F)) ∧
    (∀ (L : StableLieFamily I.M.levi₁ R.other e)
       (N : StableLieFamily I.M.levi₂ R.other (e.trans (realPush I.ψ))),
      L.A = X.A → N.A = Y.A → PairedLocalIdentity I.M L N (ringChar (LocalField.ResidueField U.F))) ∧
    (∀ q : IntegralRegularParameter P.π I.ρ.first I.M.first, PairedAt I.M X Y q.val (I.j q.val)) ∧
    (∀ q, (P.first x q).PresentsLocal X q) ∧ (∀ s, (P.second x s).PresentsLocal Y s)

/-- The nonstandard comparison, corrected term ratios, and equality of
the two elliptic sums in compact descent, with a single prime exclusion. -/
def LaurentCompactDescentStatement {E : Type t} [Field E] [ValuativeRel E] (U : ModelField E)
    [CharZero U.F] [CharP (IsLocalRing.ResidueField (valuation E).integer)
      (ringChar (LocalField.ResidueField U.F))]
    (P : CompactLieData.{t,u,v,w,a,b,i,j,k} U (ringChar (LocalField.ResidueField U.F))) : Prop :=
  max (Finset.univ.sup (fun x => pairedPrimeBound (P.pair x).ψ)) (Nat.card P.Γ) <
    ringChar (LocalField.ResidueField U.F) →
  (∀ x, CompactLieData.LaurentAt.{t,u,v,w,a,b,i,j,k,r} P x) →
  WeightedFacetIndependenceStatement.{0,0,0,0,t,t,t,r} →
  OrdinaryKernelStatement.{t} → ToralIntegralStatement.{t} →
  P.nonstandard ∧ (∀ x, (P.pair x).j (P.pair x).b₁ = (P.pair x).b₂) ∧
  (∃ R : P.X.Common → FixedCenterDiagram (DualTorus P.D) (DualTorus P.B),
    ∀ x, P.C.Realizes x (R x) ∧ (P.pair x).CorrectedRatio (R x) ∧
      ((R x).cI (P.X.dI x.val.2) : ℂ) * P.sI (P.X.eI x).1 (P.X.eI x).2.val =
      ((R x).cJ (P.X.dI x.val.2) : ℂ) * P.sJ (P.X.eJ x).1 (P.X.eJ x).2.val) ∧
  barredDescentSum P.X.barred P.X.dI P.sI = epsilonDescentSum P.X.twisted P.X.Epsilon P.X.dJ P.C.Z P.sJ ∧
  (P.standard → P.ordinary = endoscopicRegularSum P.X.twisted P.innerValues.value)

end Langlands.Endoscopy.Weighted
