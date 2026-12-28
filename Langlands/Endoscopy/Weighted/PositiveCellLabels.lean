import Langlands.Endoscopy.Weighted.BasedPointSpectra
import Langlands.Endoscopy.Weighted.CompactCellLabels
import Langlands.Endoscopy.Weighted.PositiveFaceMass
import Langlands.Endoscopy.Weighted.PositiveTerms
import Langlands.Endoscopy.Weighted.RestrictedChartProof

/-! # Finite labels for chamber cells with positive subgroup normalization -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Nonstandard InvariantCut GMFamily GeometricLie Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel RationalLie GeometricLie
universe u v w x y t z
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 14000

namespace HeightBlock.ChamberCells
variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {R : Finset E} {B : HeightBlock.{w,x,y} a} {A : B.ChamberCells R}

/-- Finite multiplicities with a class-independent density. -/
structure UnitCoeffLabels (A : B.ChamberCells R) extends A.Labels where
  unit : ∀ c, coeff c = 1

namespace UnitCoeffLabels

def point (a : Submodule ℝ E) (R : Finset E) :
    (ChamberCells.point.{w,x,y} a R 1).UnitCoeffLabels :=
  ⟨Labels.point a R 1, fun _ => rfl⟩

def product {C : HeightBlock.{w,t,z} a} {A' : C.ChamberCells R}
    (D : A.UnitCoeffLabels) (D' : A'.UnitCoeffLabels) (hs : ∀ c, SFinite (C.ν c)) :
    (A.product A' hs).UnitCoeffLabels where
  toLabels := D.toLabels.product D'.toLabels hs
  unit c := by
    change D.coeff c.1 * D'.coeff c.2 = 1
    rw [D.unit, D'.unit, one_mul]

def based (D : A.UnitCoeffLabels) (P : parabolics R a) : (A.based P).UnitCoeffLabels where
  X := D.X
  finite := D.finite
  nonempty := D.nonempty
  coeff := D.coeff
  factor := D.factor
  pos := D.pos
  volume := D.volume
  density := D.density
  unit := D.unit

theorem residual (D : A.UnitCoeffLabels) (P : parabolics R a)
    {S : Type*} [AddCommGroup S] (i : B.C → S) (b : ℂ) (q r : ℕ) (c : B.C) (j : A.I c) :
    (A.based P).residual i 1 b q r c j = b * (q : ℂ) ^ r * D.factor * Nat.card (D.X c j) :=
  (D.based P).toLabels.residual i 1 (fun c => D.unit c) b q r c j

end UnitCoeffLabels
end HeightBlock.ChamberCells

namespace LocalLieFamily
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    (b : RegularParameter π ρ S)

/-- The compact order of the stabilizer torus at the pinned class. -/
def pinnedOrder : ℕ := (U.stabilizerTorus b (U.distinguished b)).compactOrder

theorem pinnedOrder_pos : 0 < U.pinnedOrder b :=
  (U.stabilizerTorus b (U.distinguished b)).compactOrder_pos

private theorem positiveCoeff_pinned (hs : U.Standard) :
    U.positiveCoeff b (U.distinguished b) = (U.pinnedOrder b : ℂ)⁻¹ := by
  let c := U.distinguished b
  let R := U.stabilizerTorus b c
  have := R.affine
  have hi : IsClosedSubgroup C.i := by
    let p := C.parabolics.chart 0
    exact p.inclusion ▸ p.levi.isClosedSubgroup.comp p.parabolic.isClosedSubgroup
  let : TopologicalSpace (rationalPoints R.T.toGrp) := rationalPointTopology F R.T.X
  let : TopologicalSpace (rationalPoints C.G) := rationalPointTopology F C.G.X
  obtain ⟨f, -⟩ := LocalOrbit.ambient_stabilizer C.i hi (U.leviPoint b c)
    ((U.orbit b).inside c) R.j R.maximal.2.1 R.centralizes (Iso.refl _)
  exact (U.family.data b).standard_positive_mass (U.family.measures b) c (hs b) R.maximal.1 f

/-- A common chart identifies all the standard positive masses, including for
rational classes other than the pinned one. -/
theorem positiveCoeff_eq_inv (hs : U.Standard)
    (hw : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F)) (c : LeviClasses (U.y b)) :
    U.positiveCoeff b c = (U.pinnedOrder b : ℂ)⁻¹ := by
  obtain ⟨Z, hz, hr⟩ := b.property.1
  have ch := localStabilizerChart U (weylUnitCentralizer _ C.P.toSplitPinning) b Z hz
  obtain ⟨T, _, _, ha, ht, -, hT, H⟩ := ch (U.distinguished b)
  obtain ⟨W, _, _, _, hw', -, hW, K⟩ := ch c
  obtain ⟨g, -, -⟩ := hT.existsUnique_iso hr hw ht.1 hw'.1 hW
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  obtain ⟨f, -⟩ := H T (Iso.refl T)
  obtain ⟨j, -⟩ := K T g
  rw [← U.positiveCoeff_pinned b hs]
  exact ((U.family.data b).standard_positive_mass (U.family.measures b) c (hs b) ht.1 j).trans
    ((U.family.data b).standard_positive_mass (U.family.measures b) _ (hs b) ht.1 f).symm

/-- Compact orbit multiplicities, with the positive subgroup correction
included in the common real density. -/
def positiveLabels (hs : U.Standard)
    (hw : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F)) :
    (U.localCells b (U.positiveCoeff b)).UnitCoeffLabels := by
  let L := U.localLabels b (U.positiveCoeff b) hs
  refine {
    X := L.X
    finite := L.finite
    nonempty := L.nonempty
    coeff := fun _ => 1
    factor := U.halfDensity b / (U.pinnedOrder b : ℝ)
    pos := div_pos L.pos (Nat.cast_pos.mpr (U.pinnedOrder_pos b))
    volume := L.volume
    density := ?_
    unit := fun _ => rfl }
  intro c j
  rw [L.density]
  change U.positiveCoeff b c * (U.halfDensity b : ℂ) = _
  rw [U.positiveCoeff_eq_inv b hs hw c, Complex.ofReal_div, Complex.ofReal_natCast,
    one_mul, div_eq_mul_inv, mul_comm]

end LocalLieFamily
end Langlands.Endoscopy.Weighted
