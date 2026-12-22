import Langlands.Endoscopy.CoTempered.StarBounded

/-! # A finite spectral comparison for tempered packet labels -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification
open scoped Classical
universe u v w i g r o a

namespace StarSpectral
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B)

/-- Principal matching pairs, allowing distinct test spaces at distinct keys. -/
abbrev Matches (x : Key K) :=
  {p : {f : (D.L x).Coset → ℂ // (D.L x).test f} × B.S.ConnectedTest (B.P x).group //
    (D.L x).matching (D.L x).principal p.1 p.2}

/-- On a matching pair take the twisted character on the first test, or a
packet character on the connected test. -/
def row (x : Key K) : Option (B.packet x).Occ → Matches D x → ℂ
  | none => fun p => (D.L x).extendedTheta p.val.1
  | some j => fun p => B.S.theta _ ((B.packet x).label j) p.val.2.val

/-- Only the span of these finitely many rows enters the comparison. -/
def space (x : Key K) := Submodule.span ℂ (Set.range (row D x))

def vec (x : Key K) (j : Option (B.packet x).Occ) : space D x :=
  ⟨row D x j, Submodule.subset_span (Set.mem_range_self j)⟩

/-- The spectral input on two keys. Positivity on equal labels allows
nonzero cross terms between distinct labels. -/
def Comparison (x y : Key K) : Prop :=
  ∃ F : space D x →ₛₗ[starRingEnd ℂ] space D y →ₗ[ℂ] ℂ,
    F (vec D x none) (vec D y none) = 0 ∧
    (∀ j k, 0 ≤ (F (vec D x (some j)) (vec D y (some k))).re) ∧
    ∀ j k, (⟨(B.P x).group, (B.packet x).label j⟩ : TableIrr B) =
        ⟨(B.P y).group, (B.packet y).label k⟩ →
      0 < (F (vec D x (some j)) (vec D y (some k))).re

/-- Compare only distinct tempered parameters for the same group in range,
with the first of good parity. -/
def InRange (N : ℕ) : Prop :=
  ∀ x y : Key K, x.G = y.G → x.G.degree ≤ N → x.G.Tempered x.ψ → y.G.Tempered y.ψ →
    (B.P x).bad = 0 → x ≠ y → Comparison D x y

end StarSpectral

/-- Injectivity of the Jacquet table labels and preservation of good parity
under a common label with any tempered packet in the restricted table. -/
def StarSpectralStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (K : Option (Quadratic W)),
    L.TemperedInput G → StarSpectral.InRange (L.transfer K) G.degree →
    let B := (StarBounded.cut G.degree L).table K
    Function.Injective (TableOcc.code (B := B)) ∧
    ∀ (x : TableOcc B) (y : Key K) (j : (B.packet y).Occ), y.G.Tempered y.ψ →
      x.code = ⟨(B.P y).group, (B.packet y).label j⟩ → (B.P y).bad = 0

end Langlands.Endoscopy.CoTempered
