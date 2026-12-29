import Langlands.Endoscopy.Classification.TransferSquares
import Langlands.Endoscopy.Classification.IdentityFactors

/-! # Detecting the unsigned trace with arbitrary outside factors -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open scoped Classical ComplexOrder
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i g r o

/-- Recover the zero component of an arbitrary family of complex coefficients
from positivity on auxiliary squares. At the distinguished group a nonzero
complex multiple of the unsigned trace suffices to detect unitarity. -/
def OutsideFactorsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}, 0 < x.G.degree →
  (∀ (Γ : B.Globalization.{u,v,w,i,g,r,o,0} x)
      [∀ v, (Γ.pointGroup v).haar.Regular] [∀ v, (Γ.pointGroup v).haar.IsMulRightInvariant],
    Γ.Rows → ∀ d : Γ.Cmp → ℂ,
    letI := Fintype.ofFinite Γ.Cmp
    (∀ t : Γ.Tests, (∀ v, (Γ.pointGroup v).IsIdentitySquare (t v)) →
      0 ≤ ∑ y : Γ.Cmp, d y * Γ.packetProduct y t) →
    (∀ ξ : AddChar Γ.Cmp ℂ, 0 ≤ ∑ y : Γ.Cmp, d y * ξ y) ∧ 0 ≤ d 0) ∧
  (∀ [(B.group x).haar.Regular] [(B.group x).haar.IsMulRightInvariant] (c : ℂ),
    c ≠ 0 → (B.group x).PositiveSquares (fun f => c * B.arthurTrace x f) →
    (Nonempty (B.packet x).Occ → 0 < c) ∧ B.OccurrenceForms x) ∧
  (∀ [(B.group x).haar.Regular] [(B.group x).haar.IsMulRightInvariant],
    Nonempty (B.packet x).Occ →
    ∃ f : (B.group x).IdentityTest, (B.group x).SupportedSquare f ∧ B.arthurTrace x f ≠ 0)

end Langlands.Endoscopy.Classification
