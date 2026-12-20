import Langlands.Endoscopy.TwistedGL.StringProjection
import Langlands.Endoscopy.TwistedGL.OrderedWeylProof
import Langlands.Endoscopy.TwistedGL.UnitaryStringRowsProof
import Langlands.Endoscopy.TwistedGL.RowQuotientProof
import Langlands.Endoscopy.TwistedGL.ReorderingNonzeroProof
import Langlands.Endoscopy.TwistedGL.LanglandsProjectionProof

/-! # The normalized projection for the centered GL strings -/

namespace Langlands.Endoscopy.TwistedGL

open _root_.CategoryTheory GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining

universe uF uV

namespace Strings

variable {N : ℕ} {B : BlockShape N} (A : Strings B)

theorem rowWeights_strictAnti (i : Fin B.length) : StrictAnti (A.rowWeights i) := by
  intro a b hab
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr (A.levels_strictAnti i hab)) (by norm_num)

theorem firstParameter_eq_exponent_div_two (k : Fin A.first.length) :
    firstParameter B A.rows A.rowWeights k = (A.exponent k : ℂ) / 2 := by
  change (0 : ℂ) + (↑((A.exponent k : ℝ) / 2) : ℂ) = _
  simp

theorem secondOrder_antitone :
    Antitone (fun k => (firstParameter B A.rows A.rowWeights (A.secondOrder k)).re) := by
  intro i j hij
  have h : A.exponent (A.secondOrder j) ≤ A.exponent (A.secondOrder i) := by
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact ((A.second_lt_iff i j).mp hlt).elim (fun h => h.le) (fun h => h.1.ge)
  simp only [firstParameter_eq_exponent_div_two, Complex.div_ofNat_re, Complex.intCast_re]
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr h) (by norm_num)

end Strings

section Rows

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S g))
  (v : ∀ g, Fin (S g).length → ℝ) (r : Equiv.Perm (Fin (B.flatten S).length))

private theorem reorderingExistsUnique (hord : ReorderingNonzeroStatement.{uF, uV})
    (hδ : TemperedRows F B S δ) (hr : Antitone (fun k => (firstParameter B S v (r k)).re)) :
    ∃! R, IsReorderingValue.{uF, uV} F (B.flatten S) (firstBlocks F B S δ)
      (firstParameter B S v) r ψ ν R := by
  refine (hord F ψ ν (B.flatten S) (firstBlocks F B S δ) (firstParameter B S v) r ?_ hr).1
  intro k
  exact hδ ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2

set_option maxHeartbeats 2000000 in
private theorem realizesFromRowQuotients (hrow : RowQuotientStatement.{uF, uV})
    (hproj : LanglandsProjectionStatement.{uF, uV}) (hN : 0 < N)
    (hδ : TemperedRows F B S δ) (hv : ∀ g, StrictAnti (v g))
    (hr : Antitone (fun k => (firstParameter B S v (r k)).re))
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B)
    (hπ : UnitaryRowQuotients F B S δ v π) :
    RealizesStandardModule.{uF, uV} F ψ ν B S δ v r π := by
  intro Q hQ
  let := F.canonicalTopologicalData.topology
  have maps := (hrow F ψ ν B S δ (rowReversals B S) v hδ (fun g => (hv g).antitone)).2 Q hQ 0
  have proj := hproj F ψ ν hN B S δ v π hδ hv hπ Q hQ
  refine ⟨maps.1, maps.2.1, maps.2.2, ?_, fun i => (proj.1 i).2,
    proj.2.1, proj.2.2 r hr⟩
  intro i
  obtain ⟨⟨hirr, q, hq, _⟩, ⟨e⟩⟩ := proj.1 i
  exact ⟨⟨hirr, q, hq⟩, (isUnitarizable_iff_of_equiv (SmoothRep.equivOfIso e)).mpr (hπ i).2⟩

end Rows

set_option maxHeartbeats 2000000 in
private theorem stringProjectionOfRows (hunit : UnitaryStringRowsStatement.{uF, uV})
    (hrow : RowQuotientStatement.{uF, uV}) (hord : ReorderingNonzeroStatement.{uF, uV})
    (hproj : LanglandsProjectionStatement.{uF, uV}) : StringProjectionStatement.{uF, uV} := by
  intro p _ F ψ ν N hN B A τ hτ
  let δ := A.weightBlocks F τ
  have rows := hunit F ψ ν A τ hτ
  have hδ : TemperedRows F B A.rows δ := rows.1
  have hQ := (hrow F ψ ν B A.rows δ (rowReversals B A.rows) A.rowWeights hδ
    (fun i => (A.rowWeights_strictAnti i).antitone)).1
  refine ⟨A.rowWeights_strictAnti, A.firstParameter_eq_exponent_div_two, A.secondOrder_antitone,
    hδ, rows.2.1, hQ, reorderingExistsUnique.{uF, uV} F ψ ν B A.rows δ A.rowWeights
      A.secondOrder hord hδ A.secondOrder_antitone, ?_⟩
  intro J hJ
  exact realizesFromRowQuotients.{uF, uV} F ψ ν B A.rows δ A.rowWeights A.secondOrder
    hrow hproj hN hδ A.rowWeights_strictAnti A.secondOrder_antitone (A.rowProducts F J)
    (rows.2.2 J hJ)

/-- AGIKMS Lemma 3.3.1 for the two orders on centered GL strings. -/
theorem stringProjection : StringProjectionStatement.{uF, uV} :=
  stringProjectionOfRows.{uF, uV} unitaryStringRows rowQuotientFactorization
    reorderingNonzero langlandsProjectionOrderedRows

end Langlands.Endoscopy.TwistedGL
