import Langlands.Endoscopy.GeometricTransfer.KProblemRestriction

/-! # Descent and transposition of constant terms for real K-spaces -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.KOrbital
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

variable {K J : MW.KSpace} {C : Data K} (B : Data J)

/-- Closedness of the orbital zero sets on each component of the Levi. -/
def ClosedZeros : Prop :=
  ∀ j, ∀ g : (B j).orbital.tests.Test,
    letI := (B j).affine
    letI := (B j).finiteType
    IsClosed {p : Regular (J.θ j) | (B j).orbital.tests.orbital p g = 0}

theorem closedZeros_of_continuous (h : ∀ j, ∀ g : (B j).orbital.tests.Test,
    letI := (B j).affine
    letI := (B j).finiteType
    Continuous (fun p : Regular (J.θ j) => (B j).orbital.tests.orbital p g)) :
    ClosedZeros B := by
  intro j g
  let _ := (B j).affine
  let _ := (B j).finiteType
  exact isClosed_eq (h j g) continuous_const

namespace Terms
variable {B} (T : Terms C B)

/-- Common regular points are required to be dense separately in each Levi component. -/
def DenseCommon : Prop :=
  ∀ j,
    letI := (B j).affine
    letI := (B j).finiteType
    Dense {p : Regular (J.θ j) | ∃ q, (T.term j).common q p}

variable (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{0})
  (hd : T.DenseCommon) (hz : ClosedZeros B)

include orbit hd hz in
theorem kernel : (invariant C).tests.kernel ≤
    (invariant B).tests.kernel.comap T.raw.toLinearMap := by
  intro f hf
  apply (Submodule.mem_iInf _).mpr
  rintro ⟨j, p⟩
  let _ := (B j).affine
  let _ := (B j).finiteType
  let g := (T.term j).raw (f (T.along j))
  have hs : {p : Regular (J.θ j) | ∃ q, (T.term j).common q p} ⊆
      {p | (B j).orbital.tests.orbital p g = 0} := by
    rintro y ⟨q, h⟩
    exact ((T.term j).evaluation orbit h (f (T.along j))).trans
      ((Submodule.mem_iInf _).mp hf ⟨T.along j, q⟩)
  exact closure_minimal hs (hz j g) (hd j p)

/-- The continuous parabolic restriction of invariant test quotients. -/
def restrict (orbit : Transfer.Archimedean.ParabolicOrbitStatement.{0})
    (hd : T.DenseCommon) (hz : ClosedZeros B) : I C →L[ℂ] I B :=
  (invariant C).tests.kernel.liftQL ((invariant B).proj.comp T.raw)
    (fun _ hf => (Submodule.Quotient.mk_eq_zero _).mpr (T.kernel orbit hd hz hf))

theorem realizes : T.Realizes (T.restrict orbit hd hz) := fun _ => rfl

theorem Realizes.unique {r s : I C →L[ℂ] I B} (hr : T.Realizes r) (hs : T.Realizes s) : r = s := by
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨f, rfl⟩ := (invariant C).proj_surjective x
  exact (hr f).trans (hs f).symm

namespace Comparison
variable {T} {Y Z : RealStable} [IsAffineHom Y.J.X.hom] [IsAffineHom Z.J.X.hom]
  {R : ∀ i, (C i).Rows Y.E} {S : ∀ j, (B j).Rows Z.E} {Q : AuxiliaryParabolic Y.E Z.E}
  (H : T.Comparison Y Z R S Q) (par : Transfer.Archimedean.ParabolicStatement.{0})
  (auxiliary : AuxiliaryParabolicStatement.{0})
  (ht : Dense (commonRows Y Z Q C B R S)) (hc : Z.ClosedZeros)
  {L : I C →L[ℂ] Y.SI} {l : I B →L[ℂ] Z.SI}
  (hL : (matching C Y.S Y.W Y.k Y.T R).IsTransfer L.toLinearMap)
  (hl : (matching B Z.S Z.W Z.k Z.T S).IsTransfer l.toLinearMap)

/-- Stable restriction constructed from any one of the component comparisons. -/
def stable (par : Transfer.Archimedean.ParabolicStatement.{0})
    (auxiliary : AuxiliaryParabolicStatement.{0})
    (ht : Dense (commonRows Y Z Q C B R S)) (hc : Z.ClosedZeros) : Y.SI →L[ℂ] Z.SI :=
  ((H.chart H.base).stableTerm par auxiliary).restrict (H.dense ht) hc

include hL hl in
/-- Commutation as continuous linear maps, with both restrictions constructed by descent. -/
theorem commute_continuous :
    (H.stable par auxiliary ht hc).comp L = l.comp (T.restrict par.2 hd hz) := by
  apply ContinuousLinearMap.ext
  exact H.commute par.2 ((H.chart H.base).stableTerm par auxiliary) ht hc _
    (T.realizes par.2 hd hz) _ _ hL hl

include hL hl in
/-- The same identity on continuous linear forms, in fixed measure coordinates. -/
theorem transpose (d : Z.SI →L[ℂ] ℂ) :
    (d.comp l).comp (T.restrict par.2 hd hz) = (d.comp (H.stable par auxiliary ht hc)).comp L := by
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    H.commute_continuous hd hz par auxiliary ht hc hL hl]

end Comparison
end Terms
end Langlands.Endoscopy.GeometricTransfer.KOrbital
