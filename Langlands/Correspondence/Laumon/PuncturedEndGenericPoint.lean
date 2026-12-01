import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.Traits
import WeilConjectures.AlgebraicGeometry.Curve.GenericModelSpread

/-!
# The punctured end traits map to the generic point of the line

For each of the four ends `e` (`0`, `∞`, `0'`, `∞'`), the map
`puncturedEndToLine k e : Spec (endField k) ⟶ A` of the punctured henselian trait to the affine
line `A = affineLine k` is induced by the ring map `k[x] → endField k` sending the coordinate `x`
to `t ^ ε`, where `t` is the uniformizer (the image of the variable of `k(t)`) and `ε = ±1`
(`FourierEnd.coordinateExponent`). This ring map is injective: `t` is transcendental over `k`,
and so is `t⁻¹`. Hence the punctured trait maps to the generic point of `A`
(`puncturedEndToLine_base`).

## Main results

- `eval₂_endUniformizer_injective`: `k[x] → endField k`, `x ↦ t`, is injective; it is the
  composite of `k[x] → k(t) → endField k`.
- `eval₂_endLineCoordinate_injective`: `k[x] → endField k`, `x ↦ t ^ ε`, is injective; for
  `ε = -1` a polynomial `p` with `p(t⁻¹) = 0` has reverse vanishing at `t`
  (`Polynomial.eval₂_reverse_eq_zero_iff`).
- `puncturedEndToLine_base`: every point of `puncturedEnd k e` maps to the generic point of
  `affineLine k` (weil-conjectures' `AlgebraicGeometry.SpecMap_apply_eq_genericPoint`, then the
  isomorphism `affineLine.isoSpecPolynomial k`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

/-- The ring map `k[x] → endField k` sending `x` to the uniformizer `t` is injective. -/
theorem eval₂_endUniformizer_injective (e : FourierEnd) :
    Function.Injective (Polynomial.eval₂RingHom ((endRing k).subtype.comp (endConstantHom k))
      ((endUniformizer k e : endRing k) : endField k)) := by
  have h : Polynomial.eval₂RingHom ((endRing k).subtype.comp (endConstantHom k))
      ((endUniformizer k e : endRing k) : endField k) =
      (algebraMap (RatFunc k) (endField k)).comp (algebraMap k[X] (RatFunc k)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [endConstantHom, RatFunc.algebraMap_eq_C]
    · simp [endUniformizer]
  rw [h]
  exact (algebraMap (RatFunc k) (endField k)).injective.comp
    (IsFractionRing.injective k[X] (RatFunc k))

/-- The ring map `k[x] → endField k` sending `x` to the line coordinate `t ^ ε` of the end `e`
(`ε = ±1`) is injective. -/
theorem eval₂_endLineCoordinate_injective (e : FourierEnd) :
    Function.Injective (Polynomial.eval₂RingHom ((endRing k).subtype.comp (endConstantHom k))
      (endLineCoordinate k e)) := by
  have ht := eval₂_endUniformizer_injective k e
  have hε : e.coordinateExponent = 1 ∨ e.coordinateExponent = -1 := by
    cases e <;> simp [FourierEnd.coordinateExponent]
  rw [injective_iff_map_eq_zero] at ht ⊢
  intro p hp
  rcases hε with hε | hε <;> rw [endLineCoordinate, hε] at hp
  · rw [zpow_one] at hp
    exact ht p hp
  · rw [zpow_neg, zpow_one] at hp
    have ht0 : ((endUniformizer k e : endRing k) : endField k) ≠ 0 := fun h0 =>
      X_ne_zero (ht X (by simp [h0]))
    let _ : Invertible ((endUniformizer k e : endRing k) : endField k)⁻¹ :=
      invertibleOfNonzero (inv_ne_zero ht0)
    have h := (eval₂_reverse_eq_zero_iff _ _ p).2 hp
    rw [invOf_eq_inv, inv_inv] at h
    exact reverse_eq_zero.1 (ht _ h)

/-- Every point of the punctured end trait `puncturedEnd k e` maps to the generic point of the
affine line. -/
theorem puncturedEndToLine_base (e : FourierEnd) (p : puncturedEnd k e) :
    (puncturedEndToLine k e).base p = genericPoint (affineLine k) := by
  rw [puncturedEndToLine, Scheme.Hom.comp_apply,
    SpecMap_apply_eq_genericPoint _ (eval₂_endLineCoordinate_injective k e)]
  exact genericPoint_eq_of_isOpenImmersion _

end Langlands.Henniart.Laumon
