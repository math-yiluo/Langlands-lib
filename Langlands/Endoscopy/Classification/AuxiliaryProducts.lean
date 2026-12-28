import Langlands.Endoscopy.Classification.AuxiliaryPairings
import Langlands.Endoscopy.Classification.ProductWeights

/-! # The product comparison with normalized auxiliary packet sums -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Stabilization.Global

namespace Langlands.Endoscopy.Classification
open GlobalPacket
universe u v w i g r o a k

variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable.Globalization
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)

abbrev Cmp := Late.components Γ.blocks x.G.kind

def tupleTrace (π : Γ.Tuples) (t : Γ.Tests) : ℂ :=
  ∏ v, (Γ.pointGroup v).theta ((Γ.aux v).packet.label (π v)) (t v).val

/-- Component divisors in the local packet distributions. -/
def normalization : ℝ := ∏ v : Γ.V, ((Γ.aux v).key.G.kind.index : ℝ)⁻¹

/-- The component variable has already been shifted by the Arthur element. -/
def packetProduct (y : Γ.Cmp) (t : Γ.Tests) : ℂ :=
  ∏ v, (((Γ.aux v).key.G.kind.index : ℂ)⁻¹ *
    ∑ j, (Γ.aux v).packet.pairing j ((Γ.aux v).localization.full y) *
      (Γ.pointGroup v).theta ((Γ.aux v).packet.label j) (t v).val)

/-- Number of tuples indistinguishable on the allowed local tests. -/
def multiplicity (π : Γ.Tuples) : ℕ := (Finset.univ.filter fun ρ => Γ.Agree ρ π).card

/-- Inputs at the places outside the variable auxiliary set. -/
structure Factors where
  roots : PairFactors Γ.blocks
  signs : roots.Signs
  distinguished : Γ.Cmp → (B.group x).IdentityTest → ℂ
  scale : ℝ
  pos : 0 < scale

/-- Only the endoscopic side uses the finite auxiliary labels. -/
def packetSlice (Z : Γ.Factors) :
    Late.Slice Γ.blocks x.G.kind (B.group x).IdentityTest Γ.Tuples Γ.Tests where
  roots := Z.roots
  signs := Z.signs
  distinguished := Z.distinguished
  trace π t := ((Z.scale * Γ.normalization : ℝ) : ℂ) * Γ.tupleTrace π t
  chosen _ v := (Γ.conditions v).trivial.choose
  auxiliary y := Finsupp.equivFunOnFinite.symm fun π => Γ.auxiliaryPairing π y
  main _ := 0
  proper _ := 0

/-- Restricted comparison after removal of the proper terms, before expansion
of the auxiliary packet sums. -/
def PacketIdentity (Z : Γ.Factors) (M : (B.group x).IdentityTest → Γ.Tests → ℂ) : Prop :=
  letI := Fintype.ofFinite Γ.Cmp
  ∀ f t, M f t = Late.Slice.scalar (s := Γ.blocks) (k := x.G.kind) *
    ∑ y : Γ.Cmp, ((Γ.packetSlice Z).epsilon y * Z.distinguished y f) *
      ((Z.scale : ℂ) * Γ.packetProduct y t)

/-- The earlier ordinary comparison and product test map. -/
structure PacketStage (D : B.Transfers.{u,v,w,i,g,r,o,a}) where
  rows : Γ.Rows
  [regular : ∀ v, (Γ.pointGroup v).haar.Regular]
  [right : ∀ v, (Γ.pointGroup v).haar.IsMulRightInvariant]
  factors : Γ.Factors
  matched : (Γ.fibre (D := D) (Γ.packetSlice factors)).Matched
  stage : HeckeStage Γ.E
  [affine : IsAffineHom stage.G.X.hom]
  [finiteType : LocallyOfFiniteType stage.G.X.hom]
  discrete : HeckeDiscrete stage
  Q : Type k
  q : ↥(stage.U.CA stage.D) → Q
  radius : ℝ
  classValue : Q
  trace : stage.D.space →ₗ[ℂ] ℂ
  isTrace : discrete.IsTrace q radius classValue trace
  test : (B.group x).IdentityTest → Γ.Tests → stage.D.space
  squares : ∀ f, (B.group x).IsIdentitySquare f →
    ∀ t, (∀ v, (Γ.pointGroup v).IsIdentitySquare (t v)) → test f t ∈ adelicSquares stage
  compared : Γ.PacketIdentity factors (fun f t => trace (test f t))

end PacketTable.Globalization

/-- Product comparison using the auxiliary places of a globalization at each key. -/
def LocalSystem.PacketPrior (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) : Prop :=
  ∀ ψ, L.GlobalCase G ψ →
    let H := (L.table G.extension).group (G.key ψ)
    H.haar.Regular ∧ H.haar.IsMulRightInvariant ∧
    ∃ Γ : (L.table G.extension).Globalization.{u,v,w,i,g,r,o,0} (G.key ψ),
      Nonempty (Γ.PacketStage.{u,v,w,i,g,r,o,a,k} (L.transfer G.extension))

/-- Expansion, aggregate multiplicity and construction of the product prior. -/
def AuxiliaryProductsStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x),
    (∀ y t, Γ.packetProduct y t = ∑ π, (Γ.normalization * Γ.auxiliaryPairing π y) * Γ.tupleTrace π t) ∧
    (Γ.Rows → ∀ π, 0 < Γ.multiplicity π ∧ ∀ y,
      (∑ ρ, if Γ.Agree ρ π then Γ.auxiliaryPairing ρ y else 0) =
        (Γ.multiplicity π : ℂ) * Γ.auxiliaryPairing π y)) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)), L.PacketPrior.{u,v,w,i,g,r,o,a,k} G →
      L.ProductPrior.{u,v,w,i,g,r,o,a,o,g,k} G

end Langlands.Endoscopy.Classification
