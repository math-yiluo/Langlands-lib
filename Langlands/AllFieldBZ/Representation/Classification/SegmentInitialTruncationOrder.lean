import Langlands.AllFieldBZ.Representation.Classification.SegmentContentShift
import Langlands.AllFieldBZ.Representation.Classification.SegmentIntervalLinkage

/-! The precedence order and the endpoint condition survive the required operations. -/

namespace Langlands.AllFieldBZ.Classification

open LocalFieldPackage.TopologicalData SegmentContentShift

universe uF uV

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

/-- A nonempty initial truncation with interval `[a,b]` comes from `[a,b+1]`. -/
private theorem coordinates_of_lower
    {Δ Δ' : Segment.{uV,uF} T} {ρ : CuspidalDatum.{uV,uF} T} {a b : ℤ}
    (hdrop : lower Δ = some Δ') (hcoord : Δ'.HasIntegralCoordinates ρ a b) :
    Δ.HasIntegralCoordinates ρ a (b + 1) := by
  by_cases h : 2 ≤ Δ.length
  · simp only [lower, dite_eq_left h, Option.some.injEq] at hdrop
    subst Δ'
    refine ⟨hcoord.1, ?_⟩
    have hend := hcoord.2
    change b = a + ((Δ.length - 1 : ℕ) : ℤ) - 1 at hend
    omega
  · simp [lower, h] at hdrop

/-- Precedence between two surviving truncations implies original precedence. -/
theorem precedes_of_lower_precedes
    (hfree : CuspidalIntegralTwistFreeness.{uF,uV} T)
    {Δ Γ Δ' Γ' : Segment.{uV,uF} T}
    (hΔ : lower Δ = some Δ') (hΓ : lower Γ = some Γ') (hprec : Δ'.Precedes Γ') :
    Δ.Precedes Γ := by
  have hcoordΔ := Δ'.hasIntegralCoordinates_self
  obtain ⟨c, d, hcoordΓ⟩ := hcoordΔ.of_precedes_right hprec
  have hinter := (hcoordΔ.precedes_iff hfree hcoordΓ).mp hprec
  apply (coordinates_of_lower hΔ hcoordΔ).precedes_of_intervalPrecedes
    hfree (coordinates_of_lower hΓ hcoordΓ)
  rcases hinter with ⟨hac, hcb, hbd⟩
  exact ⟨hac, by omega, by omega⟩

/-- Deleting the last member of each segment preserves the order condition. -/
theorem precedenceOrderedList_filterMap_lower
    (hfree : CuspidalIntegralTwistFreeness.{uF,uV} T) (l : List (Segment.{uV,uF} T))
    (hl : T.IsPrecedenceOrderedList l) : T.IsPrecedenceOrderedList (l.filterMap lower) := by
  apply List.Pairwise.filterMap lower ?_ hl
  intro Δ Γ hnot Δ' hΔ Γ' hΓ hprec
  exact hnot (precedes_of_lower_precedes hfree (by simpa only [Option.mem_def] using hΔ)
    (by simpa only [Option.mem_def] using hΓ) hprec)

/-- A segment beginning at the successor of another end is preceded by it. -/
theorem precedes_of_base_eq_last_twist
    (hfree : CuspidalIntegralTwistFreeness.{uF,uV} T) {Δ Γ : Segment.{uV,uF} T}
    (hend : Γ.base = Δ.last.twist 1) : Δ.Precedes Γ := by
  have hcoordΔ := Δ.hasIntegralCoordinates_self
  have hcoordΓ : Γ.HasIntegralCoordinates Δ.base (Δ.length : ℤ)
      ((Δ.length : ℤ) + Γ.length - 1) := by
    refine ⟨?_, rfl⟩
    rw [hend, Segment.last, Segment.member, CuspidalDatum.twist_twist]
    congr 1
    have hlen : 1 ≤ Δ.length := Δ.length_pos
    rw [Nat.cast_sub hlen]
    push_cast
    ring
  apply hcoordΔ.precedes_of_intervalPrecedes hfree hcoordΓ
  have hΔ := Δ.length_pos
  have hΓ := Γ.length_pos
  exact ⟨by omega, by omega, by omega⟩

/-- Every precedence-ordered family satisfies the endpoint condition for homogeneity. -/
theorem precedenceOrdered_endpointSeparated
    (hfree : CuspidalIntegralTwistFreeness.{uF,uV} T)
    {r : ℕ} (segments : Fin r → Segment.{uV,uF} T) (ho : IsPrecedenceOrdered segments) :
    ∀ i j : Fin r, i < j → (segments j).base ≠ (segments i).last.twist 1 := by
  intro i j hij hend
  exact ho i j hij (precedes_of_base_eq_last_twist hfree hend)

end Langlands.AllFieldBZ.Classification
