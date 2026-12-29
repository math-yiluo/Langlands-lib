import Langlands.Stabilization.Geometric.Descent.GlobalImage

/-! # Vanishing on a part without an elliptic bounded global image -/

noncomputable section

open Langlands.Global
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.TrivialQuotient

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F} {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {W : M.Resolved}
    {T : GeometricTests (globalCharacter G) S} {D : DistributionBasis (globalCharacter G) S T}
    {N : CoefficientFamilies.{0,0,0,0} D} {a : D.Γ}

local notation "A₀" => (CoefficientCase.mk G (globalTorus G) (globalCharacter G) S T D N)

/-- Ordinary and auxiliary presentations for a single coordinate, including
only the comparison of tori needed for the vanishing argument. -/
structure ImageData (W : M.Resolved) (N : CoefficientFamilies.{0,0,0,0} D) (a : D.Γ) where
  ordinary : MeasuredSystem (q := globalExtension G) W N a rationalComponentRatio unipotentBounded
  rows : ∀ x : ↥(properRows ⟨G, globalTorus G, globalCharacter G, S, T, D, N⟩ a),
    ProperRow.Model ordinary.ambient x
  reduction : ∀ x, (rows x).Reduction (EllipticCase.toCoefficientCase ⁻¹' W.cases)
  tori : ProperTori G S (D.semisimple a) rows

variable (hs : StableReductionStatement) (ht : InvariantLeviTransportStatement)
    (hdim : DescendantDimensionStatement.{0})
    (ih : InductionHypothesis G (EllipticCase.toCoefficientCase ⁻¹' W.cases))
    (hi : InnerTori G S)

namespace ImageData

variable (Y : ImageData W N a) (hn : ¬ HasEllipticImage G S a.1)

include hn in
theorem empty (x : ↥(properRows A₀ a)) : IsEmpty (Y.rows x).Lifts :=
  ⟨fun d => hn (image_of_proper rfl (D.liesOver a) Y.tori x d)⟩

include hs ht hdim ih hn in
/-- Apply (2.9) on a lower group before any reordering of summation. -/
theorem lower_zero (x : ↥(properRows A₀ a)) : (ProperRow.label Y.ordinary.ambient x).coeff = 0 := by
  let X := Y.rows x
  have h := Y.reduction x
  have hf := (hs ht hdim W X.l X.transport X.Z _ X.R (ProperRow.induction Y.ordinary.ambient x ih)
    X.e X.elliptic X.admissible X.B X.Y h.central h.other).1
  rw [X.coefficient, hf.2]
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  exact dite_eq_right fun hd => (Y.empty hn x).false ⟨d, hd⟩

include hs ht hdim ih hn Y in
theorem proper_zero : properCoordinate N a = 0 := by
  rw [ProperRow.sum (A := A₀) (a := a) Y.ordinary.ambient]
  apply finsum_eq_zero_of_forall_eq_zero
  intro x
  rw [ProperRow.term, Y.lower_zero hs ht hdim ih hn x, mul_zero, zero_mul]

include hi hn in
theorem weight_zero (d : RationalFibre (globalExtension G) (D.semisimple a)) :
    Y.ordinary.sum.weight d = 0 := by
  by_contra hd
  exact hn (image_of_weight Y.ordinary hi d hd)

include hi hn in
theorem rational_zero : Y.ordinary.sum.endoscopicValue = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun d => mul_eq_zero_of_left (Y.weight_zero hi hn d) _

include hi hn Y in
theorem invariant_zero (ha : D.admissibleΓ a) : N.aEll a = 0 := by
  rw [(Y.ordinary.descent unipotentOutside rationalUnipotentRatio unipotentCentralProjection
    unipotentClass invariantDescent ha).2]
  exact finsum_eq_zero_of_forall_eq_zero fun d => mul_eq_zero_of_left (Y.weight_zero hi hn d) _

include hs ht hdim ih hi hn Y in
theorem endoscopic_zero (ha : D.admissibleΓ a) : N.aEndEll a = 0 := by
  by_cases hq : G.toMultipleGroup.IsQuasiSplit
  · have he : N.aEndEll a = N.aEll a :=
      DFunLike.congr_fun (((coefficientRecursion N).2.2.2.2.1 hq .elliptic a.1).1) a.2
    exact he.trans (Y.invariant_zero hi hn ha)
  exact (properCoordinate_of_not_quasi N hq a).trans (Y.proper_zero hs ht hdim ih hn)

include hs ht hdim ih hi hn in
/-- The two sides of (1.8) vanish even if there are rational lifts of weight zero. -/
theorem single (ha : D.admissibleΓ a) : SingleDescent Y.ordinary.sum N := by
  have hz (d) : fibreWeight (globalExtension G) (D.semisimple a) Y.ordinary.K
      Y.ordinary.sum.rep d = 0 := by
    simpa only [InvariantSum.weight, levels_eq] using Y.weight_zero hi hn d
  simp [SingleDescent, rationalDescentSum, hz, Y.endoscopic_zero hs ht hdim ih hi hn ha]

end ImageData

namespace PlainStableRows

variable (P : PlainStableRows W N) {p : (globalCharacter G).Part S}
    (hn : ¬ HasEllipticImage G S p) (hp : elliptic.allowed p)
    (hy : ∀ i : D.gamma p, (⟨p, i⟩ : D.Γ) ∈ N.ΓEell → Nonempty (ImageData W N ⟨p, i⟩))

include hs ht hdim ih hi hn hp hy P in
/-- Invert the zero vector on the *whole* geometric part. All extended
elliptic ordinary coordinates are tested. -/
theorem residual_zero : N.residualCoordinates elliptic p = 0 := by
  symm
  apply invert_elliptic_part N (W.elliptic P.mem) P.quasi p 0 (by simp)
  intro i he
  obtain ⟨Y⟩ := hy i he
  have ha := (((localization D).2.2 P.weyl).1 ⟨p, i⟩).mpr hp
  simp [Y.proper_zero hs ht hdim ih hn, Y.endoscopic_zero hs ht hdim ih hi hn ha]

include hs ht hdim ih hi hn hp hy in
theorem stable_zero (j : D.delta p) : N.bEll P.quasi ⟨p, j⟩ = 0 := by
  have h := P.residual_zero hs ht hdim ih hi hn hp hy
  exact DFunLike.congr_fun h j

include hs ht hdim ih hi hn hp hy in
/-- Formula (1.9) on this part. The possible nonempty fibre contributes
zero because every indicator vanishes. -/
theorem single_no_image (j : D.delta p)
    (hj : (⟨p, j⟩ : D.ΔE) ∈ N.Δell ∧ D.admissibleΔE ⟨p, j⟩) :
    SingleStable (P.data ⟨⟨p, j⟩, hj⟩) := by
  refine (P.stable_zero hs ht hdim ih hi hn hp hy j).trans (Eq.symm ?_)
  apply finsum_eq_zero_of_forall_eq_zero
  intro d
  exact dite_eq_right fun hd => hn (P.image_of_lift (j := j) ⟨hj, d, hd⟩)

end PlainStableRows
end Langlands.Stabilization.Geometric.Descent.TrivialQuotient
