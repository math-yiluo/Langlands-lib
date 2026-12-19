import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.ConjugacyBaseChange

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme

universe u
variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- Coordinates over the geometric field. The origins e and e' correspond
in the two twisted centers and ξ is the quotient of the pinned torus. -/
structure NormChart (α : G ≅ G) (θ : H ≅ H) where
  P : SplitPinning G
  Q : SplitPinning H
  e : rationalPoints G
  e' : rationalPoints H
  a : P.Iso P
  pinned : a.groupIso = adjointAt α e
  central : adjointAt θ e' = Iso.refl H
  ξ : P.torus ⟶ Q.torus
  onto : Function.Surjective (rationalPoints.map (CommGroupScheme.groupHom ξ))
  kernel : ∀ t, rationalPoints.map (CommGroupScheme.groupHom ξ) t = 1 ↔
    ∃ s, t = s * (rationalPoints.map (CommGroupScheme.groupHom a.torusIso.hom) s)⁻¹
  [torusAffine : IsAffineHom P.torus.toGrp.X.hom]
  [torusFinite : LocallyOfFiniteType P.torus.toGrp.X.hom]

attribute [instance] NormChart.torusAffine NormChart.torusFinite

namespace NormChart
variable {α : G ≅ G} {θ : H ≅ H} (N : NormChart α θ)

abbrev ξPoints := rationalPoints.map (CommGroupScheme.groupHom N.ξ)
abbrev sourceT := rationalPoints.map N.P.inclusion
abbrev targetT := rationalPoints.map N.Q.inclusion

/-- The determinant on the quotient of the pinned torus Lie algebra by the fixed subspace. -/
def twistDet : K := movingDet
  (Lie.targetMapLinear (CommGroupScheme.groupHom N.a.torusIso.hom) K)

/-- The geometric matching relation uses the same t on the two sides. -/
def Related (δ : rationalPoints H) (p : rationalPoints G) : Prop :=
  ∃ t x y, (rationalTwist α).conj x (N.sourceT t * N.e) = p ∧
    (rationalTwist θ).conj y (N.targetT (N.ξPoints t) * N.e') = δ

/-- A target point is strongly regular relative to the source if its corresponding
geometric class is strongly regular. This does not ask for rational representatives. -/
def Strong (δ : rationalPoints H) : Prop :=
  ∃ p, N.Related δ p ∧ Nonempty (RegularModel α p)

/-- The Weyl action on the quotient torus is induced by elements fixing e. -/
def WeylCompatibility : Prop :=
  ∀ y : rationalPoints H,
    (∀ t, y⁻¹ * N.targetT t * y ∈ N.targetT.range) →
    (∀ t, y * N.targetT t * y⁻¹ ∈ N.targetT.range) →
    ∃ x : rationalPoints G, (rationalTwist α).conj x N.e = N.e ∧
      ∀ t, ∃ s, x⁻¹ * N.sourceT t * x = N.sourceT s ∧
        y⁻¹ * N.targetT (N.ξPoints t) * y = N.targetT (N.ξPoints s)

end NormChart

/-- Uniqueness of the source geometric class over a fixed target point. -/
def NormClassStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    (G H : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    [IsAffineHom H.X.hom] (α : G ≅ G) (θ : H ≅ H) (N : NormChart α θ),
    N.WeylCompatibility → ∀ δ p₁ p₂, N.Related δ p₁ → N.Related δ p₂ →
      ∃ x, (rationalTwist α).conj x p₁ = p₂

variable {F : Type u} [Field F] {A B : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom A.X.hom] [IsAffineHom B.X.hom]

/-- Descent and nonvanishing of the determinant for a twist of finite outer order. -/
def NormDetStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] (A B : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom A.X.hom] [IsAffineHom B.X.hom] (α : A ≅ A) (θ : B ≅ B),
    FiniteGeometricOuterOrder α →
    ∀ N : NormChart ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso α)
      ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso θ),
      ∃ d : F, d ≠ 0 ∧ algebraMap F (AlgebraicClosure F) d = N.twistDet

/-- A geometric chart with the determinant descended to the ground field. -/
structure NormData (α : A ≅ A) (θ : B ≅ B) where
  chart : NormChart ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso α)
    ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso θ)
  weyl : chart.WeylCompatibility
  det : F
  nonzero : det ≠ 0
  descends : algebraMap F (AlgebraicClosure F) det = chart.twistDet

namespace NormData
variable {α : A ≅ A} {θ : B ≅ B} (N : NormData α θ)

def Strong (δ : rationalPoints B) : Prop :=
  N.chart.Strong (baseChangeBasePoint (toAlgebraicClosure F) B δ)

def Related (δ : rationalPoints B) (p : rationalPoints A) : Prop :=
  N.chart.Related (baseChangeBasePoint (toAlgebraicClosure F) B δ)
    (baseChangeBasePoint (toAlgebraicClosure F) A p)

/-- The coefficient d(θ*)^{1/2}. -/
def twistRoot [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] : ℂ :=
  Real.sqrt (LocalField.residueNormalizedAbsoluteValue F N.det)

end NormData

end Langlands.Endoscopy.SimultaneousTransfer
