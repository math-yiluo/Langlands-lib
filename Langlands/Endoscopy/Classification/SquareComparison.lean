import Langlands.Endoscopy.Classification.SquareForms
import Langlands.Endoscopy.Classification.LateComparison

/-! # Positive auxiliary tests for the restricted discrete comparison -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open GlobalPacket
open scoped Classical ComplexOrder
universe u v w i g r o a e j z b d

namespace PacketTable.Transfers.Fibre
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K}
    (F : D.Fibre.{u,v,w,i,g,r,o,a,e,j,z} x)

/-- Evaluate a single auxiliary trace among those occurring on the endoscopic side. -/
def Selects (ξ : F.dual) (t : F.Aux) : Prop :=
  ∀ y, ∀ l ∈ (F.R.auxiliary y).support, F.R.trace l t = if l = F.R.chosen ξ then 1 else 0

/-- The spectral term is evaluated directly on product tests. There is
no expansion of this term in the auxiliary characters here. -/
def ProductIdentity (M : (B.group x).IdentityTest → F.Aux → ℂ) : Prop :=
  letI := Fintype.ofFinite (Late.components F.blocks x.G.kind)
  ∀ f t, M f t + F.R.proper f t = Late.Slice.scalar (s := F.blocks) (k := x.G.kind) *
    ∑ y : Late.components F.blocks x.G.kind,
      (F.R.epsilon y * F.R.distinguished y f) *
        (Finsupp.linearCombination ℂ F.R.trace (F.R.auxiliary y)) t

/-- The Fourier transform includes the global orbit factor. -/
def fourier (ξ : F.dual) (f : (B.group x).IdentityTest) : ℂ :=
  letI := Fintype.ofFinite (Late.components F.blocks x.G.kind)
  Late.Slice.scalar (s := F.blocks) (k := x.G.kind) *
    ∑ y : Late.components F.blocks x.G.kind, ξ y * F.R.distinguished y f

/-- The comparison, auxiliary prescription and matching precede extraction. -/
structure RestrictedProduct (M : (B.group x).IdentityTest → F.Aux → ℂ) : Prop where
  compared : F.ProductIdentity M
  proper : ∀ f, F.R.proper f = 0
  prescribed : F.R.Prescribed
  matched : F.Matched

/-- One sufficient spectral realization at the auxiliary test, with no
restriction on the number of contributing indices. -/
def TraceSeries (M : (B.group x).IdentityTest → F.Aux → ℂ) (t : F.Aux) : Prop :=
  ∃ (I : Type d) (π : I → (B.group x).DiscreteTerm.{g,r,b}) (w : I → ℝ),
    (∀ k, 0 ≤ w k) ∧ ∀ f, HasSum (fun k => (w k : ℂ) * (B.group x).theta (π k).label f.val) (M f t)

/-- A condition on the spectral term before Fourier extraction. -/
def PositiveSelection (M : (B.group x).IdentityTest → F.Aux → ℂ) : Prop :=
  ∀ ξ : F.dual, ∃ t, F.Selects ξ t ∧ (B.group x).PositiveSquares (fun f => M f t)

/-- Positivity for individual Fourier distributions and their unsigned comparison. -/
def SquareExtracted : Prop :=
  (∀ ξ : F.dual, (B.group x).PositiveSquares (F.fourier ξ)) ∧
    ∀ f, (∑ ξ : F.dual, F.fourier ξ f) = (Late.orbitCount F.blocks x.G.kind : ℂ) * B.arthurTrace x f

end PacketTable.Transfers.Fibre

/-- A convergent discrete expansion suffices for positive selection. The
last two steps need only positive selection and the restricted product formula. -/
def SquareComparisonStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K}
    (F : D.Fibre.{u,v,w,i,g,r,o,a,e,j,z} x)
    [(B.group x).haar.Regular] [(B.group x).haar.IsMulRightInvariant]
    (M : (B.group x).IdentityTest → F.Aux → ℂ),
    (0 < x.G.degree → (∀ ξ : F.dual, ∃ t, F.Selects ξ t ∧
        F.TraceSeries.{u,v,w,i,g,r,o,a,e,j,z,b,d} M t) → F.PositiveSelection M) ∧
    (F.RestrictedProduct M → ∀ ξ t, F.Selects ξ t → ∀ f, M f t = F.fourier ξ f) ∧
    (D.ECR2 x → F.RestrictedProduct M → F.PositiveSelection M → F.SquareExtracted) ∧
    (0 < x.G.degree → F.SquareExtracted → B.UnitaryMembers x)

end Langlands.Endoscopy.Classification
