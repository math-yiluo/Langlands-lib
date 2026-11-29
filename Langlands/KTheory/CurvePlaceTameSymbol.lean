import Langlands.AnthropicFLT.Definitions.Def_AlgebraicCurve_RatFuncPlaces
import Langlands.Global.CurvePlaceFinitePolesProof
import Langlands.KTheory.TameSymbol

/-! # Tame symbols in the original residue fields of a function field

For a place `v` of a function field `F` over `k`, Milnor's tame symbol of the
normalized adic valuation `v.adicValuation` takes values in the residue field of
`v.adicValuation.valuationSubring`. This valuation subring equals the original
valuation ring `v.toValuationSubring`, and the residue equivalence induced by this
equality moves the symbol to `v.ResidueFieldˣ`.
-/

noncomputable section

universe u

open IsLocalRing Langlands.Global

namespace Langlands.KTheory

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- The valuation ring of the normalized adic valuation is the original
curve-place valuation ring; both are the same subring of `F`. -/
def curvePlaceAdicIntegerEquiv (v : AlgebraicCurve.Place k F) :
    v.adicValuation.valuationSubring ≃+* v.toValuationSubring :=
  RingEquiv.subringCongr (congrArg ValuationSubring.toSubring v.adicValuation_valuationSubring)

@[simp]
theorem coe_curvePlaceAdicIntegerEquiv (v : AlgebraicCurve.Place k F)
    (x : v.adicValuation.valuationSubring) :
    (curvePlaceAdicIntegerEquiv v x : F) = x :=
  rfl

/-- The order of a unit for the normalized adic valuation is its curve-place order. -/
theorem valuationOrder_adicValuation (v : AlgebraicCurve.Place k F) (a : Fˣ) :
    valuationOrder v.adicValuation a = v.ord (a : F) :=
  rfl

/-- Milnor's tame symbol with values in the original curve-place residue field. -/
def curvePlaceTameSymbol (v : AlgebraicCurve.Place k F) (a b : Fˣ) :
    v.ResidueFieldˣ :=
  Units.map (ResidueField.mapEquiv (curvePlaceAdicIntegerEquiv v)).toMonoidHom
    (tameSymbol v.adicValuation a b)

/-- Milnor's signed quotient lies in the original valuation ring of the place. -/
theorem signedQuotient_mem_curvePlace (v : AlgebraicCurve.Place k F) (a b : Fˣ) :
    (-1 : F) ^ (v.ord (a : F) * v.ord (b : F)) * (a : F) ^ v.ord (b : F) *
        (b : F) ^ (-v.ord (a : F)) ∈ v.toValuationSubring := by
  have h := (curvePlaceAdicIntegerEquiv v
    (v.adicValuation.valuationSubring.unitGroupMulEquiv
      (tameSymbolUnit v.adicValuation a b) : v.adicValuation.valuationSubring)).property
  rwa [coe_curvePlaceAdicIntegerEquiv, ValuationSubring.coe_unitGroupMulEquiv_apply,
    val_tameSymbolUnit] at h

/-- The reduction formula: the symbol is the residue, in the original valuation ring,
of any element whose image in `F` is Milnor's signed quotient. -/
theorem curvePlaceTameSymbol_eq_residue (v : AlgebraicCurve.Place k F) (a b : Fˣ)
    (x : v.toValuationSubring)
    (hx : (x : F) = (-1 : F) ^ (v.ord (a : F) * v.ord (b : F)) * (a : F) ^ v.ord (b : F) *
        (b : F) ^ (-v.ord (a : F))) :
    (curvePlaceTameSymbol v a b : v.ResidueField) = residue v.toValuationSubring x := by
  change residue v.toValuationSubring (curvePlaceAdicIntegerEquiv v
    (v.adicValuation.valuationSubring.unitGroupMulEquiv
      (tameSymbolUnit v.adicValuation a b) : v.adicValuation.valuationSubring)) = _
  congr 1
  apply Subtype.ext
  rw [coe_curvePlaceAdicIntegerEquiv, ValuationSubring.coe_unitGroupMulEquiv_apply,
    val_tameSymbolUnit, hx]
  rfl

/-- The reduction formula with the signed quotient as an element of the original
valuation ring. -/
theorem coe_curvePlaceTameSymbol (v : AlgebraicCurve.Place k F) (a b : Fˣ) :
    (curvePlaceTameSymbol v a b : v.ResidueField) =
      residue v.toValuationSubring
        ⟨(-1 : F) ^ (v.ord (a : F) * v.ord (b : F)) * (a : F) ^ v.ord (b : F) *
          (b : F) ^ (-v.ord (a : F)), signedQuotient_mem_curvePlace v a b⟩ :=
  curvePlaceTameSymbol_eq_residue v a b _ rfl

/-- Milnor's orientation in the original valuation ring: a unit `u` of the valuation
ring paired with an element of order one has symbol the residue of `u`. -/
theorem curvePlaceTameSymbol_unit_uniformizer (v : AlgebraicCurve.Place k F)
    (u : v.toValuationSubringˣ) (a π : Fˣ) (ha : (a : F) = ((u : v.toValuationSubring) : F))
    (hπ : v.ord (π : F) = 1) :
    (curvePlaceTameSymbol v a π : v.ResidueField) =
      residue v.toValuationSubring (u : v.toValuationSubring) := by
  have hr : v.ord (a : F) = 0 := by rw [ha]; exact v.ord_coe_unit u
  apply curvePlaceTameSymbol_eq_residue
  rw [hr, hπ, ha]
  simp

/-- If both units and their inverses are integral at the place, the symbol is one. -/
theorem curvePlaceTameSymbol_eq_one_of_integral (v : AlgebraicCurve.Place k F) (a b : Fˣ)
    (ha : (a : F) ∈ v.toValuationSubring) (hai : (a : F)⁻¹ ∈ v.toValuationSubring)
    (hb : (b : F) ∈ v.toValuationSubring) (hbi : (b : F)⁻¹ ∈ v.toValuationSubring) :
    curvePlaceTameSymbol v a b = 1 := by
  have hu (x : Fˣ) (hx : (x : F) ∈ v.toValuationSubring)
      (hxi : (x : F)⁻¹ ∈ v.toValuationSubring) :
      x ∈ v.adicValuation.valuationSubring.unitGroup := by
    rw [Valuation.mem_unitGroup_iff]
    apply le_antisymm (v.mem_iff_adicValuation_le_one.mp hx)
    have h := v.mem_iff_adicValuation_le_one.mp hxi
    rw [map_inv₀, inv_le_one₀ (pos_iff_ne_zero.mpr (v.adicValuation_ne_zero x.ne_zero))] at h
    exact h
  change Units.map (ResidueField.mapEquiv (curvePlaceAdicIntegerEquiv v)).toMonoidHom
      (tameSymbol v.adicValuation
        (⟨a, hu a ha hai⟩ : v.adicValuation.valuationSubring.unitGroup).val
        (⟨b, hu b hb hbi⟩ : v.adicValuation.valuationSubring.unitGroup).val) = 1
  rw [tameSymbol_unitGroup_unitGroup, map_one]

/-- The tame symbols of a fixed pair of units are one outside the union of the
pole sets of `a`, `a⁻¹`, `b` and `b⁻¹`. -/
theorem curvePlaceTameSymbol_support_subset (a b : Fˣ) :
    {v : AlgebraicCurve.Place k F | curvePlaceTameSymbol v a b ≠ 1} ⊆
      ({v | (a : F) ∉ v.toValuationSubring} ∪ {v | (a : F)⁻¹ ∉ v.toValuationSubring}) ∪
        ({v | (b : F) ∉ v.toValuationSubring} ∪ {v | (b : F)⁻¹ ∉ v.toValuationSubring}) := by
  intro v hv
  by_contra hi
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hi
  exact hv (curvePlaceTameSymbol_eq_one_of_integral v a b hi.1.1 hi.1.2 hi.2.1 hi.2.2)

/-- Over a perfect constant field, the tame symbols of a fixed pair of units are one
outside a finite set of places. -/
theorem curvePlaceTameSymbol_support_finite [PerfectField k]
    [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
    (a b : Fˣ) :
    {v : AlgebraicCurve.Place k F | curvePlaceTameSymbol v a b ≠ 1}.Finite :=
  (((curvePlaceFinitePoles k F (a : F)).union (curvePlaceFinitePoles k F (a : F)⁻¹)).union
    ((curvePlaceFinitePoles k F (b : F)).union
      (curvePlaceFinitePoles k F (b : F)⁻¹))).subset
    (curvePlaceTameSymbol_support_subset a b)

end Langlands.KTheory
