import Langlands.Endoscopy.Classification.AuxiliaryProducts

/-! # Common auxiliary labels for the two trace expansions -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Classification
universe u v w i g r o

namespace PacketTable.Globalization
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)

/-- All tuples of restricted irreducible characters, including labels absent
from the auxiliary packets. -/
abbrev AwayLabel := ∀ v, Set.range (fun π : (Γ.pointGroup v).Irr.{g,r} =>
  fun t : (Γ.pointGroup v).IdentityTest => (Γ.pointGroup v).theta π t.val)

def awayLabel (π : ∀ v, (Γ.pointGroup v).Irr.{g,r}) : Γ.AwayLabel :=
  fun v => ⟨_, π v, rfl⟩

def packetLabel (π : Γ.Tuples) : Γ.AwayLabel :=
  Γ.awayLabel fun v => (Γ.aux v).packet.label (π v)

/-- Count all occurrences with this restricted character. Use one off the
packet support so that the normalization stays positive there. -/
def labelCount (l : Γ.AwayLabel) : ℕ :=
  max 1 (Finset.univ.filter fun π => Γ.packetLabel π = l).card

def traceScale (Z : Γ.Factors) (l : Γ.AwayLabel) : ℝ :=
  Z.scale * Γ.normalization * Γ.labelCount l

def awayTrace (Z : Γ.Factors) (l : Γ.AwayLabel) (t : Γ.Tests) : ℂ :=
  (Γ.traceScale Z l : ℂ) * ∏ v, (l v).val (t v)

/-- Average the local pairing products over each common label. -/
def awayCoefficients (y : Γ.Cmp) : Γ.AwayLabel →₀ ℂ :=
  ∑ π, Finsupp.single (Γ.packetLabel π)
    (Γ.auxiliaryPairing π y / (Γ.labelCount (Γ.packetLabel π) : ℂ))

end PacketTable.Globalization

/-- An independent family on the whole auxiliary spectrum, the expansion of
normalized packet products, and the exact character prescription. -/
def LateAuxiliaryLabelsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)
    [∀ v, (Γ.pointGroup v).haar.Regular] [∀ v, (Γ.pointGroup v).haar.IsMulRightInvariant]
    (Z : Γ.Factors), 0 < x.G.degree → Γ.Rows →
      (∀ l, 0 < Γ.traceScale Z l) ∧ LinearIndependent ℂ (Γ.awayTrace Z) ∧
      (∀ y t, Finsupp.linearCombination ℂ (Γ.awayTrace Z) (Γ.awayCoefficients y) t =
        (Z.scale : ℂ) * Γ.packetProduct y t) ∧
      (∀ y π, Γ.awayCoefficients y (Γ.packetLabel π) = Γ.auxiliaryPairing π y) ∧
      ∃ chosen : AddChar Γ.Cmp ℂ → Γ.AwayLabel,
        (∀ ξ y, Γ.awayCoefficients y (chosen ξ) = ((Γ.packetSlice Z).epsilon⁻¹ * ξ) y) ∧
        ∀ ξ, ∃ π : Γ.Tuples, (∀ v, π v ∈ (Γ.aux v).positive) ∧ chosen ξ = Γ.packetLabel π

end Langlands.Endoscopy.Classification
