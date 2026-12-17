import Langlands.Endoscopy.Weighted.DescentReindex
import Langlands.Endoscopy.Weighted.EllipticParameters
import Langlands.Endoscopy.Weighted.FixedCenterIndices

/-! # Both descent sums in the same centre coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe u v w l k

namespace EllipticDiagram

variable {T : Type u} {B : Type v} {E : Type w} {Λ : Type l}
  [CommGroup T] [CommGroup B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] (D : EllipticDiagram.{u,v,w,l,k} T B E Λ)

/-- Identification of the centres entering both nested sums with those used
in the fixed centre calculation, at one contributing parameter. -/
structure RealizesCenters (Z : ∀ q, D.Epsilon q → Subgroup T) (x : D.Common)
    (P : FixedCenterDiagram T B) : Prop where
  projection : P.τ = (D.proj x.val.2).τ
  ambient : P.G = D.twisted.G
  levi : P.M = D.twisted.M
  fixedAmbient : P.fixedG = D.twisted.fixedG
  fixedLevi : P.fixedM = D.twisted.fixedM
  endoscopicLevi : P.M' = D.twisted.M'
  induced : P.Gs = D.twisted.induced x.val.1
  epsilonLevi : P.Lε = Z x.val.1 (D.forward x.val.1 x.val.2)
  barredLevi : P.barR = (D.barred x.val.2).M
  barredEndoscopic : P.barH = (D.barred x.val.2).M'
  barredAmbient : P.barL = (D.barred x.val.2).G
  barredFixed : P.barL = (D.barred x.val.2).fixedG
  barredInduced : P.barLs = (D.barred x.val.2).induced ((D.proj x.val.2).project x.val.1)

end EllipticDiagram

/-- In (16) both coefficients can be evaluated with the same real
determinant. Moreover the two indices needed from (13) and ellipticity
for the fixed centre calculation are nonzero. -/
def CommonDescentStatement : Prop :=
  ∀ {T : Type u} {B : Type v} {E : Type w} {Λ : Type l}
    [CommGroup T] [CommGroup B] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype Λ] (D : EllipticDiagram.{u,v,w,l,k} T B E Λ)
    [Fintype D.twisted.inducedElliptic] [∀ L, Fintype (D.barred L).inducedElliptic]
    [∀ q, Fintype (D.Epsilon q)] [Fintype D.Common],
    D.Compatible → D.CenterProduct →
    ∀ (Z : ∀ q, D.Epsilon q → Subgroup T) (P : D.Common → FixedCenterDiagram T B),
    (∀ x, D.RealizesCenters Z x (P x)) →
    (∀ x : D.Common, (P x).barL.relIndex (P x).barLs ≠ 0 ∧
      (P x).fiberIndex ≠ 0 ∧ D.dI x.val.2 = D.dJ x.val.1 (D.forward x.val.1 x.val.2)) ∧
    ∀ (sI : ∀ L, (D.barred L).inducedElliptic → ℂ)
      (sJ : ∀ q : D.twisted.inducedElliptic, D.Epsilon q.val → ℂ),
      (barredDescentSum D.barred D.dI sI =
        ∑ x : D.Common, ((P x).cI (D.dI x.val.2) : ℂ) *
          sI (D.eI x).1 (D.eI x).2.val) ∧
      epsilonDescentSum D.twisted D.Epsilon D.dJ Z sJ =
        ∑ x : D.Common, ((P x).cJ (D.dI x.val.2) : ℂ) *
          sJ (D.eJ x).1 (D.eJ x).2.val

end Langlands.Endoscopy.Weighted
