import Langlands.Endoscopy.CoTempered.TableJacquet
import Langlands.Representation.Exponents.WeylBranchMultiplicityExtraction
import Langlands.Representation.Filtration.LengthTwoMatching

/-! # Occurrence from a positive Jacquet count on a packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General
open scoped Classical

universe t v k i g r o w u

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {E : Type u} [Field E] [TopologicalSpace E]
    {H H' : B.C.G} {n : ℕ}

namespace TableLevi

/-- The parabolic as a `ClassicalLevi`, with classical factor the group of `H'`. -/
def toClassicalLevi (L : TableLevi B E H H' n) (hn : 0 < n) : ClassicalLevi E L.P where
  M := L.M
  U := L.U
  decomp := L.decomp
  closed := L.closed
  k := n
  pos := hn
  H := (B.Y.group H').X
  equiv := L.equiv

/-- A positive Jordan–Hölder multiplicity of `ρ ⊠ τ` gives an occurrence of `ρ ⊠ τ` as an
irreducible quotient of a subrepresentation of the normalized Jacquet module. -/
theorem occurs_of_multiplicity (L : TableLevi B E H H' n) (hn : 0 < n)
    (π : SmoothRep.{0,g,r} ℂ (B.Y.group H).X) (ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear n E))
    (τ : SmoothRep.{0,g,r} ℂ (B.Y.group H').X) {m : ℕ} (hm : 0 < m)
    (h : L.Multiplicity π ρ τ m) : (L.toClassicalLevi hn).Occurs π ρ τ := by
  unfold Multiplicity at h
  dsimp only at h
  refine ⟨?_, WeylBranchPieces.isSubquotient_of_positive_multiplicity h hm⟩
  obtain ⟨l, s, hs, rfl⟩ := h
  obtain ⟨⟨j, ⟨e⟩⟩⟩ := (Nat.card_pos_iff.mp hm).1
  exact LengthTwo.isIrreducible_of_equiv e (hs j)

end TableLevi

namespace TableJacquetData
variable {W : Type w} (D : TableJacquetData.{t,v,k,i,g,r,o,w,u} B E W)

/-- A positive coefficient of an actual Jacquet operator comes from a parabolic of `levi` along
which `seg ρ d ⊠ τ'` occurs in the Jacquet module of `π`. -/
theorem exists_occurs_of_coeff_pos {jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)}
    (hj : D.Actual jac) {ρ : W} {d : ℕ} {u u' : TableIrr B} (hr : 0 < D.rank ρ)
    (hc : 0 < jac ρ d (Finsupp.single u 1) u') :
    ∃ L : TableLevi B E u.1 u'.1 (D.rank ρ), D.levi u.1 (D.rank ρ) u'.1 = some L ∧
      (L.toClassicalLevi hr).Occurs ((B.Y.group u.1).model u.2) (D.seg ρ d)
        ((B.Y.group u'.1).model u'.2) := by
  have h := hj ρ d u u'
  unfold Count at h
  revert h
  cases hL : D.levi u.1 (D.rank ρ) u'.1 with
  | none => intro h; simp only at h; omega
  | some L =>
    intro h
    exact ⟨L, rfl, L.occurs_of_multiplicity hr _ _ _ hc h⟩

end TableJacquetData

end Langlands.Endoscopy.CoTempered
