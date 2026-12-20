import Langlands.Endoscopy.Weighted.LaurentCompactDescent

/-! # A single ambient rank bound for the nonstandard comparisons in compact descent -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection ValuativeRel Langlands.Ngo.Nonstandard

universe t u v w a b i j k r

/-- The rank bound on the original datum controls both members of every
induced pair. Only the local lattice and splitting conditions remain as
arithmetic tests in addition to the size bound on the residue prime. -/
def UniformCompactDescentStatement {E : Type t} [Field E] [ValuativeRel E] (U : ModelField E)
    [CharZero U.F] [CharP (IsLocalRing.ResidueField (valuation E).integer)
      (ringChar (LocalField.ResidueField U.F))]
    (P : CompactLieData.{t,u,v,w,a,b,i,j,k} U (ringChar (LocalField.ResidueField U.F))) (N : ℕ) : Prop :=
  Module.finrank ℤ P.D.X ≤ N →
  (∀ x, Module.finrank ℤ (P.pair x).first.X ≤ N ∧ Module.finrank ℤ (P.pair x).second.X ≤ N) ∧
  (max 2 (eventualBound N) < ringChar (LocalField.ResidueField U.F) →
   (¬ ringChar (LocalField.ResidueField U.F) ∣ Nat.card P.Γ) →
   (∀ x, (P.pair x).ψ.LatticeCompatible (ringChar (LocalField.ResidueField U.F))) →
   (∀ x, CompactLieData.LaurentAt.{t,u,v,w,a,b,i,j,k,r} P x) →
   WeightedFacetIndependenceStatement.{0,0,0,0,t,t,t,r} →
   P.nonstandard ∧ (∀ x, (P.pair x).j (P.pair x).b₁ = (P.pair x).b₂) ∧
   (∃ R : P.X.Common → FixedCenterDiagram (DualTorus P.D) (DualTorus P.B),
     ∀ x, P.C.Realizes x (R x) ∧ (P.pair x).CorrectedRatio (R x) ∧
       ((R x).cI (P.X.dI x.val.2) : ℂ) * P.sI (P.X.eI x).1 (P.X.eI x).2.val =
       ((R x).cJ (P.X.dI x.val.2) : ℂ) * P.sJ (P.X.eJ x).1 (P.X.eJ x).2.val) ∧
   barredDescentSum P.X.barred P.X.dI P.sI = epsilonDescentSum P.X.twisted P.X.Epsilon P.X.dJ P.C.Z P.sJ ∧
   (P.standard → P.ordinary = endoscopicRegularSum P.X.twisted P.innerValues.value))

end Langlands.Endoscopy.Weighted
