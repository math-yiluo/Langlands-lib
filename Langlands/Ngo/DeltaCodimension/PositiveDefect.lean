import Langlands.Ngo.DeltaCodimension.RootCodimension
import Langlands.Ngo.DeltaCodimension.RootCodimensionProof
import Langlands.Algebra.RootValuation.BoundedLabels

/-! # The extra unit of codimension for positive defect -/

set_option autoImplicit false

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation

/-- A nonempty root valuation stratum of positive defect `δ` has arc codimension
at least `δ + 1`. -/
theorem positiveDefect.{u, v, r, s} : PositiveDefectStatement.{u, v, r, s} := by
  intro k ι X Y _ _ _ _ _ _ _ _ _ P _ _ b hgood F w ζ m hζ hS δ hδ hsum
  let c := conductor (Local.lieAction k P w)
  have he : stratumIndex k P w m = δ + c := by
    have hnum : (∑ i, m i) + orderOf w * c = 2 * orderOf w * (δ + c) := by
      rw [hsum]
      change orderOf w * (2 * δ + c) + orderOf w * c = _
      ring
    exact (congrArg (· / (2 * orderOf w)) hnum).trans
      (Nat.mul_div_cancel_left _ (Nat.mul_pos (by decide) (orderOf_pos w)))
  obtain ⟨hN, _, hcost⟩ := (boundedLabels_spec k (Local.toralLie k X) ι P.weylGroup
    (Local.lieAction k P) δ).2 w m δ le_rfl hsum
  let N := uniformLevel (finrank k (Local.toralLie k X)) δ
  have hlevel : 2 * stratumIndex k P w m < N := he.symm ▸ hN
  obtain ⟨_, _, harc, hcodim⟩ :=
    (rootCodimension k ι X Y P b hgood F w ζ m hζ hS).2 N hlevel
  rw [harc, hcodim, he]
  obtain ⟨_, y, hy, _⟩ := hS
  exact ENat.natCast_le_natCast.mpr (hcost (rootForm k P) ζ ⟨y, hy⟩ hδ)

end Langlands.Ngo.DeltaCodimension
