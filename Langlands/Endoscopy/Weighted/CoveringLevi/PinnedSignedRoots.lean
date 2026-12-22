import Langlands.Endoscopy.Weighted.CoveringLevi.PinnedLieTarget
import Langlands.Endoscopy.Weighted.DiagramUnramifiedRoots
import Langlands.Endoscopy.Weighted.HyperspecialExponential.LieBound

/-! # Signed roots on a common torus of a covering Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CoveringLevi.PinnedLieTarget

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open GeometricLie RationalLie Nonstandard CharZeroLocalField LocalGalois LocalGalois.Separable
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (D : PinnedLieTarget M X T₀)

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

omit [CharZero F] in
/-- The dimension part of the exponential bound suffices in positive dimension. -/
theorem odd_of_dim (hd : 0 < Module.finrank F (Additive (lieKernel D.S.toGrp F))) :
    2 < residueChar F := by
  obtain ⟨e, he, _, hp⟩ := IntegralExponential.dimension_bound D.m.bound
  have := Nat.mul_pos hd he
  omega

structure CommonRoots where
  a : ∀ i, (D.R.rootField i)ˣ
  d : ∀ i, (D.R.rootField i)ˣ
  χ : ∀ i, D.R.rootField i →*₀ ℂ
  asymmetric : ∀ i, ¬D.R.Symmetric i → ∀ z, z ≠ 0 → χ i z = 1
  tame : ∀ i, TameRootCharacter (χ i)

namespace CommonRoots

variable {D} (U : D.CommonRoots)

def data (ε : rationalPoints D.S.toGrp) : DiagramTransferRoots D.R :=
  ⟨D.q.s, U.a, U.χ, fun i => ((D.R.orbit i).scaleUnit (D.R.value ε i))⁻¹ * U.d i⟩

def target : PinnedLieTarget M X T₀ :=
  { D with q := U.data D.m.ε, J := D.J }

variable (ho : 2 < residueChar F)
variable (r : DiagramTorusMatch D.R) {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : r.ε ^ n = 1)

/-- A group-side chart with the same integral root orbits. The exponential
    argument and the semisimple shift are allowed to vary. -/
def source : MatchedRoots F where
  D := D.D
  D' := D.D'
  E := M.datum
  A := D.A
  B := D.B
  H := D.H
  G := D.G
  T := D.T
  P := D.P
  C := D.C
  K := D.L
  S := D.S
  R := D.R
  m := r
  q := U.data r.ε
  h := D.h
  c := D.c
  odd := ho
  n := n
  order := hn
  torsion := hε
  roots := D.J.restriction
  asymmetric := U.asymmetric
  tame := U.tame

variable (D) in
omit [CharZero F] in
private theorem root_eq (q : DiagramTransferRoots D.R) (j : q.LieIndex) :
    (⟨diagramToralPoint D.G D.L (D.C.lieImage r.barred) (D.G.datum.root j.val),
      r.fields q D.h j⟩ : D.R.rootField (q.index j)) = D.R.lieValue r.ε r.X (q.index j) := by
  apply Subtype.ext
  change diagramToralPoint D.G D.L (D.C.lieImage r.barred) (D.G.datum.root j.val) = _
  rw [DiagramTorusMatch.barred, DiagramAmbient.lieImage, DiagramRootCover.barred_coordinates]
  exact (q.lieValue_index r.ε D.h r.roots r.X r.splitting r.x r.y r.coord 0 j).symm

private theorem rescale {L : Type} [Field L] (a d : Lˣ) (x : L) :
    x / a.val / (a⁻¹ * d).val = x / d.val := by
  rw [div_eq_mul_inv x a.val, Units.val_mul, Units.val_inv_eq_inv_val,
    mul_comm x, mul_div_mul_left _ _ (inv_ne_zero a.ne_zero)]

theorem argument (j : D.q.LieIndex) :
    (⟨diagramToralPoint D.G D.L (D.C.lieImage r.barred) (D.G.datum.root j.val),
      r.fields D.q D.h j⟩ : D.R.rootField (D.q.index j)) /
      ((U.data r.ε).b (D.q.index j)).val =
    rootFieldDifferential D.L D.S (D.R.character (D.q.index j)) r.X / (U.d (D.q.index j)).val := by
  rw [root_eq D r D.q j]
  exact rescale ((D.R.orbit _).scaleUnit (D.R.value r.ε _)) _ _

abbrev product (r : DiagramTorusMatch D.R) :=
  (U.data r.ε).lieDeltaII (D.C.lieImage r.barred) (r.fields _ D.h)

theorem product_eq :
    letI : Fintype D.q.LieIndex := Fintype.ofFinite _
    U.product r = ∏ j : D.q.LieIndex, U.χ (D.q.index j)
      (rootFieldDifferential D.L D.S (D.R.character (D.q.index j)) r.X / (U.d (D.q.index j)).val) := by
  let : Fintype D.q.LieIndex := Fintype.ofFinite _
  exact Finset.prod_congr rfl fun j _ => congrArg (U.χ (D.q.index j)) (U.argument r j)

/-- Agreement of the norm differentials on the symmetric Lie roots suffices.
    The change of the orbit multiplier cancels in the ratio. -/
theorem product_congr (hd : ∀ j : D.q.LieIndex,
    torusDifferential D.L D.S (D.R.character (D.q.index j)) D.m.X =
      torusDifferential D.L D.S (D.R.character (D.q.index j)) r.X) :
    U.product D.m = U.product r := by
  rw [U.product_eq D.m, U.product_eq r]
  refine Finset.prod_congr rfl fun j _ => ?_
  have he : rootFieldDifferential D.L D.S (D.R.character (D.q.index j)) D.m.X =
      rootFieldDifferential D.L D.S (D.R.character (D.q.index j)) r.X := Subtype.ext (hd j)
  rw [he]

/-- Equality of the base factors for the two pinning systems. -/
theorem base_eq (E : MatchedPinning (U.source ho r hn hε))
    (τ : LieOrbitFactor.Transport E.orbit U.target.orbit)
    (hχ : τ.PullsCharacter)
    (P : LieSplitting.PinningChange E.p U.target.Z.splitting τ)
    (hd : ∀ j : D.q.LieIndex, torusDifferential D.L D.S (D.R.character (D.q.index j)) D.m.X =
      torusDifferential D.L D.S (D.R.character (D.q.index j)) r.X) :
    U.target.orbit.base = E.orbit.base :=
  P.base_eq hχ (Units.ext (U.product_congr r hd))

end CommonRoots

variable (hK : ∀ z : D.L, ‖z‖ = spectralNorm F D.L z) (ho : 2 < residueChar F)
  (r : DiagramTorusMatch D.R) {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : r.ε ^ n = 1)

/-- Choose the characters and the signed denominator once on the chart. -/
def signed : D.CommonRoots where
  a := (D.R.transferRoots D.m.regular hK ho D.q.s D.m.ε).a
  d := D.R.signedDenominator D.m.regular hK
  χ := (D.R.transferRoots D.m.regular hK ho D.q.s D.m.ε).χ
  asymmetric := by
    let N := D.R.normCharacters D.m.regular hK
    exact N.asymmetric (N.extend (DiagramRootChart.spectral_residue_lt hK) ho) D.q.s _ _
  tame := D.R.transferRoots_tame D.m.regular hK ho D.q.s D.m.ε

/-- The type three correction and the leading constant both disappear
    for an unramified matching torus in the prime-to-period case. -/
theorem signed_normalization (hp : ¬residueChar F ∣ D.T.n)
    (hs : IsSplitTorus (baseChanged F (inertiaFixedField F) D.S.toGrp)) :
    let R := (D.signed hK ho).source ho r hn hε
    R.q.UnitData ∧ R.q.leading R.m.ε = 1 ∧ typeThreeCorrection R.q.factor = 1 := by
  have hu := D.R.unitData_of_unramified D.m.regular hK ho D.q.s r.ε hp hs D.m.split
  exact ⟨hu, (D.R.transferRoots D.m.regular hK ho D.q.s r.ε).normalization r.ε r.hexp r.continuous
    r.split r.bound ho hn hε hp hu.character hu.group hu.lie⟩

theorem signed_corrected (hp : ¬residueChar F ∣ D.T.n)
    (hs : IsSplitTorus (baseChanged F (inertiaFixedField F) D.S.toGrp)) :
    let R := (D.signed hK ho).source ho r hn hε
    correctedDeltaII R.q.factor (R.R.value (R.m.ε * R.m.g)) =
      R.q.lieProduct R.m.ε R.m.X := by
  let R := (D.signed hK ho).source ho r hn hε
  have he := R.q.corrected_eq R.m.ε R.m.hexp R.m.continuous R.m.split R.m.bound
    R.odd R.order R.torsion R.m.nilpotent R.m.exponential R.tame
  have hl : R.q.leading R.m.ε = 1 := (D.signed_normalization hK ho r hn hε hp hs).2.1
  rw [hl, Units.val_one, one_mul] at he
  exact he

end Langlands.Endoscopy.Weighted.CoveringLevi.PinnedLieTarget
