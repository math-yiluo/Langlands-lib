import Langlands.Endoscopy.Transfer.UnitLemma.Datum
import Langlands.Endoscopy.Transfer.TwistedNormalization
import Langlands.Endoscopy.TwistedTransferFactor.GeometricTerms
import Langlands.Endoscopy.Weighted.GeometricFixedCoset

/-! # The reference match for the unramified absolute factor

`Reference` and `UnramifiedParameters` take geometric data with the
torus correspondence. The inertia conditions are separate.
`ReferenceStatement` itself works with abstract relative terms and does not quantify over
geometric data.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme GaloisPointComparison SimultaneousTransfer Spherical
open TwistedTransferFactor Weil.Local.SepClosed LocalGalois.Separable HarmonicAnalysis
open scoped SimultaneousTransfer.PointInstances
universe u

section Data
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {N : NormData α θ} {E : Auxiliary θ φ}
  {D : Source α} {S : Stable E} {U : SourceLevel D} {V : AuxiliaryLevel S}

/-- The maximal unramified integral subgroup in the coordinates of the norm chart. -/
def NRIntegral (closureIso : SeparableClosure F ≃ₐ[F] AlgebraicClosure F)
    (K : IntegralModel ↥𝒪[F] F G) (x : rationalPoints (baseChanged F (AlgebraicClosure F) G)) : Prop :=
  baseChangeCoeffEquiv F (AlgebraicClosure F) G x ∈ (Weighted.unramifiedUnit K).map
    (G.affinePointMap (CommAlgCat.ofHom closureIso.toAlgHom))

/-- A unit in an algebraic extension of a local field, using the integral closure. -/
def RootUnit (F : Type u) [Field F] [ValuativeRel F] {K : Type u} [Field K] [Algebra F K]
    (x : Kˣ) : Prop :=
  letI : Algebra ↥𝒪[F] K := ((algebraMap F K).comp (algebraMap ↥𝒪[F] F)).toAlgebra
  IsIntegral ↥𝒪[F] (x : K) ∧ IsIntegral ↥𝒪[F] (↑(x⁻¹) : K)

/-- Tests on the integral reference diagram and the root data used for its second term.
These tests do not specify the splitting invariant or the relative third term. -/
structure Reference (K : SourceHyperspecial U) (L : TargetHyperspecial V)
    {M : GeometricDatum N E} (X : M.Terms) (o : N.Pairs E) where
  closureIso : SeparableClosure F ≃ₐ[F] AlgebraicClosure F
  source : o.val.2 ∈ U.K
  target : o.val.1.val ∈ V.L
  pinned : NRIntegral closureIso K.model N.chart.e
  central : NRIntegral closureIso L.endoscopic N.chart.e'
  conjugator : NRIntegral closureIso K.model (X.diagram o).x
  conjugator' : NRIntegral closureIso L.endoscopic (X.diagram o).y
  coordinate : NRIntegral closureIso K.model (N.chart.sourceT (X.diagram o).t)
  norm : NRIntegral closureIso L.endoscopic (N.chart.targetT (N.chart.ξPoints (X.diagram o).t))
  split : IsSplitTorus (baseChanged F (inertiaFixedField F) (X.diagram o).T.toGrp)
  aUnit : ∀ r ∈ (X.diagram o).roots.R, RootUnit F ((X.diagram o).roots.a r)
  chi : ∀ r ∈ (X.diagram o).roots.R,
    ∀ x ∈ TransferFactor.rootFieldUnits (X.diagram o).roots.ρ r,
    (¬ TransferFactor.IsSymmetric (X.diagram o).roots.ρ r ∨ RootUnit F x) → X.χ o r x = 1

/-- The matrix and z-pair conditions on inertia in the normalized coordinates. -/
structure UnramifiedParameters (M : GeometricDatum N E) : Prop where
  trivial : ∀ w ∈ localInertia F (AlgebraicClosure F), M.a w = 1
  inertia : ∀ w ∈ localInertia F (AlgebraicClosure F), (1, w) ∈ M.datum.group
  auxiliary : ∀ w, ∀ h : w ∈ localInertia F (AlgebraicClosure F),
    (M.zPair.ξ ⟨(1, w), inertia w h⟩).val = (1, w)

end Data

/-- Normalize the discriminant-free factor by the second term at a reference
match and test independence of the reference by the first and third terms. -/
def ReferenceStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : Source α)
    (E : Auxiliary θ φ) (S : Stable E) (B : Factors N D S)
    (P : RelativeTerms F (N.Pairs E)), RelativeAgreement B.relative P .prime →
    ∀ o : N.Pairs E, ∃ C : Factors N D S, C.relative = B.relative ∧ C.Δ o = P.II o ∧
      IsAbsolute P .prime C.Δ ∧
      (∀ b, IsAbsolute P .prime b → b o = P.II o → b = C.Δ) ∧
      (∀ t, C.Δ t = P.II t ↔ (P.splitting t).value * P.III t o = (P.splitting o).value) ∧
      ∀ (δ : Regular φ) (R : N.Representatives E δ) (f : SchwartzBruhat (rationalPoints G)),
        transferSum D (rawFactor C) δ R f = (↑(P.II o / B.Δ o) : ℂ) * transferSum D (rawFactor B) δ R f

end Langlands.Endoscopy.Transfer.UnitLemma
