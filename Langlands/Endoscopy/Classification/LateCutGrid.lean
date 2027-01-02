import Langlands.Endoscopy.Classification.LateSquareProducts

/-! # Local matching decompositions for the two sides of an ordered cut -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
open scoped Classical TensorProduct
namespace Langlands.Endoscopy.Classification
open Packet GlobalPacket PacketTable
universe u v w i g r o a l m

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace Transfers

/-- A decomposition as an actual sum of source tests with pure matches. -/
structure CutList (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (s : A (B.P x).I) (f : (B.group x).IdentityTest) where
  n : ℕ
  source : Fin n → (B.group x).IdentityTest
  target : Fin n → (D.E x s).Tests
  matches' : ∀ j, (D.E x s).Matches (source j).val (target j)
  total : f.val = ∑ j, (source j).val

namespace CutList
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {s : A (B.P x).I} {f : (B.group x).IdentityTest}
    (L : D.CutList x s f)

def pos (j : Fin L.n) : ℂ :=
  B.pointDistribution (D.E x s).split.pos.param (D.E x s).posPacket 0 (L.target j).1.val

def neg (j : Fin L.n) : ℂ :=
  B.pointDistribution (D.E x s).split.neg.param (D.E x s).negPacket 0 (L.target j).2.val

end CutList
end Transfers

namespace Globalization
variable (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : Γ.AuxTransfers.{u,v,w,i,g,r,o,a})
    (c : Late.blockCuts Γ.blocks x.G.kind) (f : (B.group x).IdentityTest) (t : Γ.Tests)

/-- Use the ordered cut itself at every place, before taking the central quotient. -/
structure CutGrid where
  main : E.CutList x (Γ.atPlace.localization.replicate c.val) f
  aux : ∀ v, (U v).CutList (Γ.aux v).key ((Γ.aux v).localization.replicate c.val) (t v)

namespace CutGrid
variable {Γ E U c f t} (G : Γ.CutGrid E U c f t)

abbrev Choice := Fin G.main.n × (∀ v, Fin (G.aux v).n)

def pos (j : G.Choice) : ℂ := G.main.pos j.1 * ∏ v, (G.aux v).pos (j.2 v)

def neg (j : G.Choice) : ℂ := G.main.neg j.1 * ∏ v, (G.aux v).neg (j.2 v)

end CutGrid

/-- A pure pair of outside factors together with the full finite grid
on the variable places. The two lower functionals are tested separately. -/
def GridTensor {X : Type l} [AddCommGroup X] [Module ℂ X]
    {Y : Type m} [AddCommGroup Y] [Module ℂ Y] (L : X →ₗ[ℂ] ℂ) (R : Y →ₗ[ℂ] ℂ)
    (p : X ⊗[ℂ] Y × ℂ) : Prop :=
  ∃ (G : Γ.CutGrid E U c f t) (b d : ℂ) (P : G.Choice → X) (Q : G.Choice → Y),
    p.1 = ∑ j, P j ⊗ₜ[ℂ] Q j ∧ p.2 = b * d ∧
    (∀ j, L (P j) = b * G.pos j) ∧ (∀ j, R (Q j) = d * G.neg j)

def gridSpan {X : Type l} [AddCommGroup X] [Module ℂ X]
    {Y : Type m} [AddCommGroup Y] [Module ℂ Y] (L : X →ₗ[ℂ] ℂ) (R : Y →ₗ[ℂ] ℂ) :
    Submodule ℂ (X ⊗[ℂ] Y × ℂ) :=
  Submodule.span ℂ {p | Γ.GridTensor E U c f t L R p}

end Globalization
end PacketTable

/-- Evaluate the lower product at the projection of the actual ordered cut.
Only second point relations enter the grid evaluation. -/
def LateCutGridStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)
    (E : B.Transfers.{u,v,w,i,g,r,o,a}) (U : Γ.AuxTransfers.{u,v,w,i,g,r,o,a})
    (c : Late.blockCuts Γ.blocks x.G.kind) (f : (B.group x).IdentityTest) (t : Γ.Tests),
    (E.OrbitalMatches x → (∀ v, (U v).OrbitalMatches (Γ.aux v).key) →
      Nonempty (Γ.CutGrid E U c f t)) ∧
    (E.PointECR2 x → (∀ v, (U v).PointECR2 (Γ.aux v).key) →
      let z := Late.barCut Γ.blocks x.G.kind c
      (∀ G : Γ.CutGrid E U c f t, ∑ j, G.pos j * G.neg j = Γ.variableProduct f t z) ∧
      ∀ {X : Type l} [AddCommGroup X] [Module ℂ X] {Y : Type m} [AddCommGroup Y] [Module ℂ Y]
        (L : X →ₗ[ℂ] ℂ) (R : Y →ₗ[ℂ] ℂ) (p : X ⊗[ℂ] Y × ℂ),
        p ∈ Γ.gridSpan E U c f t L R →
        (TensorProduct.lid ℂ ℂ) (TensorProduct.map L R p.1) = p.2 * Γ.variableProduct f t z)

end Langlands.Endoscopy.Classification
