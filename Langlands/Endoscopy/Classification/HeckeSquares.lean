import Langlands.Endoscopy.Classification.SquareComparison
import Langlands.Endoscopy.Classification.ComponentSystem
import Langlands.Endoscopy.Classification.LateStages
import Langlands.Stabilization.Global.HeckeDiscrete

/-! # Positivity from squares in the ordinary discrete Hecke fibre -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexOrder ComplexConjugate
open Langlands.Global Langlands.Stabilization.Global

namespace Langlands.Endoscopy.Classification
universe u v w i g r o a j z k

/-- Finite sums of tests given by convolution squares of integrable weights. -/
def adelicSquares {E : Type} [Field E] [NumberField E] (X : HeckeStage E)
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] :
    AddSubmonoid X.D.space :=
  let vol : Measure (AdelicGroupPoints E X.G) := Measure.haar
  AddSubmonoid.closure {f | ∃ b : AdelicGroupPoints E X.G → ℂ, Integrable b vol ∧
    f.val = fun y => ∫ s, conj (b s⁻¹) * b (s⁻¹ * y) ∂vol}

variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.Transfers.Fibre
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K}
    (F : D.Fibre.{u,v,w,i,g,r,o,a,0,j,z} x)

/-- An ordinary Hecke class over the number field of the comparison.
The test map must implement the product comparison at that class. -/
structure SquareModel where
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
  squares : ∀ ξ : F.dual, ∃ t, F.Selects ξ t ∧
    ∀ χ : (B.group x).X →* ℂˣ, IsOpen (χ.ker : Set (B.group x).X) →
      ∀ hl : IsLocallyConstant (fun y => (χ y : ℂ)), (∀ y, ‖(χ y : ℂ)‖ = 1) →
      ∀ (hn : ∀ y, y ∉ (B.group x).identity → (χ y : ℂ) = -1) f,
        test ((B.group x).identitySquare χ hl hn f) t ∈ adelicSquares stage

attribute [instance] SquareModel.affine SquareModel.finiteType

/-- Evaluate the entire selected discrete trace, with all its multiplicities. -/
def SquareModel.main {F : D.Fibre.{u,v,w,i,g,r,o,a,0,j,z} x}
    (P : F.SquareModel.{u,v,w,i,g,r,o,a,j,z,k}) (f : (B.group x).IdentityTest) (t : F.Aux) : ℂ :=
  P.trace (P.test f t)

end PacketTable.Transfers.Fibre

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W)

/-- Earlier comparison and product tests at every key in the global range. -/
def SquarePrior (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, L.GlobalCase G ψ →
    let H := (L.table G.extension).group (G.key ψ)
    H.haar.Regular ∧ H.haar.IsMulRightInvariant ∧
    ∃ (F : (L.transfer G.extension).Fibre.{u,v,w,i,g,r,o,a,0,j,z} (G.key ψ))
      (P : F.SquareModel.{u,v,w,i,g,r,o,a,j,z,k}), F.RestrictedProduct P.main

/-- The late input contains the signed Fourier positivity and the unsigned trace. -/
def SquareInput (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, L.GlobalCase G ψ →
    let H := (L.table G.extension).group (G.key ψ)
    H.haar.Regular ∧ H.haar.IsMulRightInvariant ∧
    ∃ F : (L.transfer G.extension).Fibre.{u,v,w,i,g,r,o,a,0,j,z} (G.key ψ), F.SquareExtracted

/-- Change just the predicate at the late step. -/
def squareComparisons (C : Comparisons W) : Comparisons W :=
  { C with late := L.SquareInput.{u,v,w,i,g,r,o,a,j,z} }

end LocalSystem

/-- Positivity on the entire discrete compression, its application to the
selected tests, and the two late implications for the component convention. -/
def HeckeSquaresStatement : Prop :=
  (∀ {E : Type} [Field E] [NumberField E] {X : HeckeStage E}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (S : HeckeDiscrete X)
    {Q : Type k} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q) (M : X.D.space →ₗ[ℂ] ℂ),
    S.IsTrace q t c M → ∀ f ∈ adelicSquares X, 0 ≤ M f) ∧
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K}
    (F : D.Fibre.{u,v,w,i,g,r,o,a,0,j,z} x) (P : F.SquareModel.{u,v,w,i,g,r,o,a,j,z,k}),
    F.PositiveSelection P.main) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W) (G : Index (Quadratic W)),
    let A := L.componentClaims (L.squareComparisons.{u,v,w,i,g,r,o,a,j,z} C)
    (A.AllParameters G → L.SquarePrior.{u,v,w,i,g,r,o,a,j,z,k} G → A.unitarityInput G) ∧
    ((∀ ψ, ¬ L.GlobalCase G ψ → (L.table G.extension).UnitaryMembers (G.key ψ)) →
      A.unitarityInput G → A.UnitaryStage G)

end Langlands.Endoscopy.Classification
