import Langlands.Geometry.Building.KPMoyPrasadCongruenceExistence
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedLiftTransport

/-! # Automorphism equivariance of the congruence Moy–Prasad homomorphism -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)

/-- Equivariance at two apartment points means that the automorphism and its differential
identify the two depth subgroups and lattices, and the quotient square commutes. -/
def MoyPrasadEquivariantAt (θ : G ≅ G) (x x' : P.Apartment) (r s : ℝ≥0)
    (φ : P.BaseMoyPrasadHom hG hP h x r s)
    (φ' : P.BaseMoyPrasadHom hG hP h x' r s) : Prop :=
  let f := rationalPoints.map θ.hom
  let d := GenericLie.map ↥𝒪[F] θ.hom
  (∀ t : ℝ≥0, t = r ∨ t = s →
    (P.minimalCongruentMoyPrasad h x t).map f = P.minimalCongruentMoyPrasad h x' t ∧
    (P.moyPrasadLie hG hP h x t).map d = P.moyPrasadLie hG hP h x' t) ∧
  MoyPrasadHom.Commutes f d.toAddMonoidHom φ φ'

end ParahoricBuildingData

/-- The congruence homomorphism commutes with the transport of apartment points over
the maximal unramified field. -/
def UnramifiedMoyPrasadCongruenceEquivarianceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))) [IsAffineHom H.X.hom]
    (B B' : MaximalUnramified.BuildingData F H)
    (hT : IsTorus B.centralizer.Z) (hT' : IsTorus B'.centralizer.Z)
    (θ : H ≅ H) (x : B.Apartment) (x' : B'.Apartment),
    B.AutomorphismMapsPoint B' θ x x' →
    ∀ r s : ℝ≥0, r ≤ s → MoyPrasadCongruenceRange r s →
    ∀ (φ : B.UnramifiedMoyPrasadHom hT x r s) (φ' : B'.UnramifiedMoyPrasadHom hT' x' r s),
    B.IsMoyPrasadCongruenceHom hT x φ → B'.IsMoyPrasadCongruenceHom hT' x' φ' →
    let f := rationalPoints.map θ.hom
    let d := GenericLie.map (fixedFieldIntegers F) θ.hom
    (∀ t : ℝ≥0, t = r ∨ t = s →
      (B.minimalCongruentMoyPrasad hT x t).map f = B'.minimalCongruentMoyPrasad hT' x' t ∧
      (B.moyPrasadDepthLie hT x t).map d = B'.moyPrasadDepthLie hT' x' t) ∧
    MoyPrasadHom.Commutes f d.toAddMonoidHom φ φ'

/-- The congruence case of KP Theorem 13.5.1 (2), given the compatibility of
rational automorphisms with unramified apartment lifts. -/
def BaseMoyPrasadCongruenceEquivarianceStatement : Prop :=
  MoyPrasadUnramifiedLiftTransportStatement.{u} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
    (θ : G ≅ G) (x x' : P.Apartment), P.AutomorphismMapsPoint θ x x' →
    ∀ r s : ℝ≥0, r ≤ s → MoyPrasadCongruenceRange r s →
    ∀ (φ : P.BaseMoyPrasadHom hG hP h x r s) (φ' : P.BaseMoyPrasadHom hG hP h x' r s),
    P.IsBaseMoyPrasadCongruenceHom hG hP h x φ →
    P.IsBaseMoyPrasadCongruenceHom hG hP h x' φ' →
    P.MoyPrasadEquivariantAt hG hP h θ x x' r s φ φ'

/-- Automorphism equivariance of the specified integer-shift homomorphism over the
maximal unramified field and over the base field. -/
def MoyPrasadCongruenceEquivarianceStatement : Prop :=
  UnramifiedMoyPrasadCongruenceEquivarianceStatement.{u} ∧
    BaseMoyPrasadCongruenceEquivarianceStatement.{u}

end Langlands.Geometry.Building
