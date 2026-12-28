import Langlands.Endoscopy.Classification.HeckeSquares
import Langlands.Endoscopy.Classification.AuxiliaryTraceWeights

/-! # Fourier positivity from the restricted comparison on products of squares -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexOrder ComplexConjugate
open Langlands.Global Langlands.Stabilization.Global

namespace Langlands.Endoscopy.Classification
universe u v w i g r o a j z k

variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.Transfers.Fibre
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K}
    (F : D.Fibre.{u,v,w,i,g,r,o,a,0,j,z} x)

/-- The auxiliary factors tested at a finite collection of places. The
coefficients may already incorporate fixed tests at other places. -/
structure AuxiliaryExpansion where
  V : Type
  [finite : Fintype V]
  place : V → FinitePlace F.E
  injective : Function.Injective place
  away : ∀ v, place v ≠ F.place
  H : V → LocalGroup.{g}
  [regular : ∀ v, (H v).haar.Regular]
  [right : ∀ v, (H v).haar.IsMulRightInvariant]
  index : ∀ v, (H v).identity.toSubgroup.index = 1 ∨ (H v).identity.toSubgroup.index = 2
  J : Type j
  [terms : Fintype J]
  π : ∀ v, J → (H v).Irr.{g,r}
  product : (∀ v, (H v).IdentityTest) → F.Aux
  weight : Late.components F.blocks x.G.kind → J → ℂ
  factor : ∀ y t, (Finsupp.linearCombination ℂ F.R.trace (F.R.auxiliary y)) (product t) =
    ∑ l, weight y l * ∏ v, (H v).theta (π v l) (t v).val
  selected : ∀ ξ : F.dual, ∃ l : J, ∃ c : ℝ, 0 < c ∧ ∀ y,
    (∑ i, if ∀ v, (H v).SameRestriction (π v i) (π v l) then weight y i else 0) =
      (c : ℂ) * F.R.auxiliary y (F.R.chosen ξ)

attribute [instance] AuxiliaryExpansion.finite AuxiliaryExpansion.regular
  AuxiliaryExpansion.right AuxiliaryExpansion.terms

/-- The full discrete trace on product tests. No individual auxiliary
character is required to be positive or Hermitian. -/
structure ProductStage where
  stage : HeckeStage F.E
  [affine : IsAffineHom stage.G.X.hom]
  [finiteType : LocallyOfFiniteType stage.G.X.hom]
  discrete : HeckeDiscrete stage
  Q : Type k
  q : ↥(stage.U.CA stage.D) → Q
  radius : ℝ
  classValue : Q
  trace : stage.D.space →ₗ[ℂ] ℂ
  isTrace : discrete.IsTrace q radius classValue trace
  test : (B.group x).IdentityTest → F.Aux → stage.D.space
  aux : F.AuxiliaryExpansion
  squares : ∀ (f : (B.group x).IdentityTest), (B.group x).IsIdentitySquare f →
    ∀ t, (∀ v, (aux.H v).IsIdentitySquare (t v)) → test f (aux.product t) ∈ adelicSquares stage

attribute [instance] ProductStage.affine ProductStage.finiteType

def ProductStage.main {F : D.Fibre.{u,v,w,i,g,r,o,a,0,j,z} x}
    (P : F.ProductStage.{u,v,w,i,g,r,o,a,j,z,k}) (f : (B.group x).IdentityTest) (t : F.Aux) : ℂ :=
  P.trace (P.test f t)

end PacketTable.Transfers.Fibre

/-- Earlier product comparison and test realization in the global range. -/
def LocalSystem.ProductPrior (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, L.GlobalCase G ψ →
    let H := (L.table G.extension).group (G.key ψ)
    H.haar.Regular ∧ H.haar.IsMulRightInvariant ∧
    ∃ (F : (L.transfer G.extension).Fibre.{u,v,w,i,g,r,o,a,0,j,z} (G.key ψ))
      (P : F.ProductStage.{u,v,w,i,g,r,o,a,j,z,k}), F.RestrictedProduct P.main

/-- The use of ECR2 is confined to the unsigned comparison in the late step. -/
def ProductWeightsStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K}
    (F : D.Fibre.{u,v,w,i,g,r,o,a,0,j,z} x) (P : F.ProductStage.{u,v,w,i,g,r,o,a,j,z,k}),
    F.RestrictedProduct P.main → ∀ ξ : F.dual, (B.group x).PositiveSquares (F.fourier ξ)) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W) (G : Index (Quadratic W)),
    let A := L.componentClaims (L.squareComparisons.{u,v,w,i,g,r,o,a,j,z} C)
    (A.AllParameters G → L.ProductPrior.{u,v,w,i,g,r,o,a,j,z,k} G → A.unitarityInput G) ∧
    ((∀ ψ, ¬ L.GlobalCase G ψ → (L.table G.extension).UnitaryMembers (G.key ψ)) →
      A.unitarityInput G → A.UnitaryStage G)

end Langlands.Endoscopy.Classification
