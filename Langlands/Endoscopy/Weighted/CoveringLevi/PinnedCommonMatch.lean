import Langlands.Endoscopy.Weighted.CoveringLevi.PinnedSignedRoots

/-! # Symmetric roots at a common barred point of a covering Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CoveringLevi

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GaloisPointComparison
open GeometricLie RationalLie Nonstandard CharZeroLocalField LieOrbitFactor LocalGalois
open scoped _root_.CategoryTheory.MonObj ValuativeRel GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} (D : PinnedLieTarget M X T₀)

/-- The Lie product read from the matching data of the expansion. -/
def MatchedRoots.explicitLie (R : MatchedRoots F) : ℂ :=
  R.q.lieDeltaII (R.C.lieImage R.m.barred) (R.m.fields R.q R.h)

namespace PinnedLieTarget

variable (r : DiagramTorusMatch D.R)

omit [CharZero F] in
/-- An orbit representing a root of the common centralizer has the
    same norm value at both semisimple shifts. -/
theorem common_sign (j : D.q.LieIndex) :
    D.R.value D.m.ε (D.q.index j) = D.R.value r.ε (D.q.index j) := by
  rcases D.q.represents j with h | h
  · exact (D.h.value_single D.m.ε D.m.roots _ _ h).trans
      (D.h.value_single r.ε r.roots _ _ h).symm
  · exact (DiagramFolding.value_double D.m.ε D.m.roots _ _ h).1.trans
      (DiagramFolding.value_double r.ε r.roots _ _ h).1.symm

omit [CharZero F] in
theorem common_root
    (hc : ∀ i, D.m.coverPoint (M.datum.datum.root i) = r.coverPoint (M.datum.datum.root i))
    (j : D.G.I) (hj : D.R.RootSymmetric j) :
    diagramToralPoint D.G D.L (D.C.lieImage D.m.barred) (D.G.datum.root j) =
      diagramToralPoint D.G D.L (D.C.lieImage r.barred) (D.G.datum.root j) := by
  obtain ⟨k, rfl⟩ := D.c.symmetric j hj
  rw [DiagramAmbient.lieImage, DiagramAmbient.lieImage, ← D.c.root_value, ← D.c.root_value]
  exact (algebraMap D.L (SeparableClosure F)).injective (hc k)

omit [CharZero F] in
private theorem root_from_lie (j : D.q.LieIndex) :
    (D.R.lieValue r.ε r.X (D.q.index j) : D.L) =
      diagramToralPoint D.G D.L (D.C.lieImage r.barred) (D.G.datum.root j.val) := by
  rw [DiagramTorusMatch.barred, DiagramAmbient.lieImage, DiagramRootCover.barred_coordinates]
  exact D.q.lieValue_index r.ε D.h r.roots r.X r.splitting r.x r.y r.coord 0 j

omit [CharZero F] in
theorem common_differential
    (hc : ∀ i, D.m.coverPoint (M.datum.datum.root i) = r.coverPoint (M.datum.datum.root i)) :
    ∀ j : D.q.LieIndex, torusDifferential D.L D.S (D.R.character (D.q.index j)) D.m.X =
      torusDifferential D.L D.S (D.R.character (D.q.index j)) r.X := by
  intro j
  have he : D.R.lieValue D.m.ε D.m.X (D.q.index j) = D.R.lieValue r.ε r.X (D.q.index j) := by
    apply Subtype.ext
    rw [D.root_from_lie D.m, D.root_from_lie r, D.common_root r hc j.val j.property.2.1]
  rw [DiagramRootChart.lieValue, DiagramRootChart.lieValue, D.common_sign r j] at he
  have hx := (div_left_inj'
    ((D.R.orbit (D.q.index j)).scaleUnit (D.R.value r.ε (D.q.index j))).ne_zero).mp he
  exact congrArg Subtype.val hx

/-- Presentation of the source matching data on the same root chart
    as the target. The barred points may differ by a central coordinate. -/
structure CommonMatch (R : MatchedRoots F) where
  U : D.CommonRoots
  target : D.q = U.data D.m.ε
  r : DiagramTorusMatch D.R
  odd : 2 < residueChar F
  n : ℕ
  order : ¬residueChar F ∣ n
  torsion : r.ε ^ n = 1
  source : R = U.source odd r order torsion
  point : ∀ i, D.m.coverPoint (M.datum.datum.root i) = r.coverPoint (M.datum.datum.root i)

namespace CommonMatch

variable {D} {R : MatchedRoots F} (C : D.CommonMatch R)

include C in
theorem product :
    D.q.lieDeltaII (D.C.lieImage D.m.barred) (D.m.fields D.q D.h) = R.explicitLie := by
  have h := congrArg (fun q : DiagramTransferRoots D.R =>
    q.lieDeltaII (D.C.lieImage D.m.barred) (D.m.fields q D.h)) C.target
  exact h.trans ((C.U.product_congr C.r (D.common_differential C.r C.point)).trans
    (congrArg MatchedRoots.explicitLie C.source.symm))

include C in
theorem base_eq (E : MatchedPinning R) (τ : Transport E.orbit D.orbit)
    (hχ : τ.PullsCharacter) (P : LieSplitting.PinningChange E.p D.Z.splitting τ) :
    D.orbit.base = E.orbit.base :=
  P.base_eq hχ (Units.ext C.product)

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

variable (D) (hK : ∀ z : D.L, ‖z‖ = spectralNorm F D.L z) (ho : 2 < residueChar F)
  (r : DiagramTorusMatch D.R) {n : ℕ} (hn : ¬residueChar F ∣ n) (hε : r.ε ^ n = 1)

def ofSigned (hq : D.q = D.R.transferRoots D.m.regular hK ho D.q.s D.m.ε)
    (he : D.m.coverPoint = r.coverPoint) :
    D.CommonMatch ((D.signed hK ho).source ho r hn hε) where
  U := D.signed hK ho
  target := hq
  r := r
  odd := ho
  n := n
  order := hn
  torsion := hε
  source := rfl
  point i := by rw [he]

end CommonMatch
end PinnedLieTarget
end Langlands.Endoscopy.Weighted.CoveringLevi
