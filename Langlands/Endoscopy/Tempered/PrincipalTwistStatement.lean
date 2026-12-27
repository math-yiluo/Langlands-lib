import Langlands.Endoscopy.CoTempered.OrderedSingle
import Langlands.Endoscopy.Tempered.SignedBlockLinesStatement
import Langlands.Endoscopy.Tempered.ExtensionDeterminationStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered Whittaker HarmonicAnalysis BaseChange
universe u v w i g r o a e k

/-- Match after transporting the GL test and weighting it by the smooth
character in the comparison of representations. -/
def WeightedPrincipal {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a}) (y : Key K)
    {X : Type g} [TopologicalSpace X] (α : X ≃ₜ (D.gl y).glGroup.X)
    (χ : (D.gl y).glGroup.X →* ℂˣ) (hc : IsLocallyConstant fun z => (χ z : ℂ))
    (f : SchwartzBruhat X) (h : B.S.ConnectedTest (B.P y).group) : Prop :=
  (D.gl y).matching (D.gl y).principal
    (schwartzBruhatWeight (fun z => (χ z : ℂ)) hc (Hecke.TestFunction.pullback α.symm f)) h

set_option maxHeartbeats 2400000 in
/-- Transport of the standard quotient normalization with an auxiliary
character, its spectral characterization, and the ordered chart for a cycle of nonzero total flip. -/
def PrincipalTwistStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})
    {x : Key K} {p : B.Presentation x} {L : B.GeneralLinear}
    {θ : ∀ b, MulAut (L.points b)} (P : L.Sources p θ) (U : L.Twists p),
    L.Descends p θ P U →
    ∀ j, let b := p.gl j
    let Z := P b ⟨j,rfl⟩
    let π := (L.factor b).representation
    let μ := (L.group (B.C.dim b)).haar
    (B.C.dim b < x.G.degree → Z.I.IsIrreducible ∧
      TemperedGLCoordinates.{g,r,e,k} (B.C.dim b) π (θ b) Z.N Z.χ) →
    Continuous (θ b) → ∀ (y : Key K) (S : PairedExtension.Standard D y),
    S.I.IsIrreducible → D.ECR1 y → (∀ φ, ∃ h, (D.gl y).matching (D.gl y).principal φ h) →
    ∀ (α : L.points b ≃ₜ* (D.gl y).glGroup.X) (χ : (D.gl y).glGroup.X →* ℂˣ)
      (hc : IsLocallyConstant fun z => (χ z : ℂ)),
    μ.map α = (D.gl y).glGroup.haar → (∀ z, α (θ b z) = (D.gl y).twist (α z)) →
    (∀ z, χ ((D.gl y).twist z) = χ z) →
    (∀ n : Z.N, ∃ m : S.N, α n.val = m.val ∧ Z.χ n = χ m.val * S.χ m) →
    ∀ E : π.Equiv ((twist χ ((D.gl y).glGroup.model (D.gl y).rep).representation).comp α.toMonoidHom),
    let M := WeightedPrincipal D y α.toHomeomorph χ hc
    (∀ ℓ : functionals Z.N Z.χ π, ℓ.val.comp (U.T b).toLinearMap = ℓ.val) ∧
    (∀ v, (D.gl y).extension (E v) = E (U.T b v)) ∧
    (∀ (q : Z.I.IntertwiningMap π) v, (D.gl y).extension (E (q v)) = E (q (Z.twist.op v))) ∧
    (∀ f, ∃ h, M f h) ∧
    (∀ A : Extension (θ b) π, (∀ f h, M f h → twistedDistribution μ π (L.rep b).property
      A.toLinearMap f = B.S.connectedValue (B.P y) (B.packet y) h) ↔ A.toLinearEquiv = U.T b) ∧
    ∀ ε : ZMod 2, ε ≠ 0 →
      (∀ f z, LeviCycles.single U b ε f z → ∀ h, M f h →
        B.S.connectedValue (B.P y) (B.packet y) h = z) ∧
      (PairedExtension.BlockImage B b y.G y.field_eq y.ψ →
        ∀ (Y : LocalGroup.{g}) (β : (B.group y).X ≃ₜ Y.X)
          (R : SchwartzBruhat (L.points b) → SchwartzBruhat Y.X → Prop),
        (∀ f h, M f h → R f (Hecke.TestFunction.pullback β.symm h.val)) →
        OrderedSingle.Chart D P j ε Y
          ((Generic.tableStable B _ (B.packet y)).comp (Hecke.TestFunction.pullback β).toLinearMap) R)

end Langlands.Endoscopy.Tempered
