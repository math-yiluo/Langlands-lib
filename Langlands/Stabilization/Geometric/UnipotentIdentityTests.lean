import Langlands.Stabilization.Geometric.UnipotentIdentityBasis

/-! Ordinary test expansions for the selected identity levels. -/

noncomputable section
open Langlands.Global Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}

/-- Use the factors already selected by restriction of the rational series. -/
def UnipotentSeries.Pair.splitLifts {Y : A.Enlargement S} (P : UnipotentSeries.Pair Y) :
    Y.SplitLifts P.C where
  toUnipotentLifts := P.Q.P
  original y := (P.P.P.rep (P.R.old y)).orbitalClass
  added := P.R.added
  factors := P.R.factors

namespace OrbitalLevis.OrdinaryIntegrals

variable {L : OrbitalLevis A} [PartialOrder L.Index] {Y : L.Level S} {W : L.WeylOrders}
    (D : OrdinaryIntegrals W Y)

theorem induced_tensor (i : L.Index) (y : (D.series ↑i).C) (f : A.T.space)
    (g : (L.levi i).M.T.space) (hg : (L.levi i).constantTerm f g) :
    (D.unit ↑i ⊤ y * ∑ x, D.ind ↑i ⊤ y x * OrbitalLift.value ((D.series ⊤).P.P.measure x) f) *
      (Y.sub i).P.orbital ((D.series ↑i).R.added y) (D.t i) =
    Y.r i ((D.series ↑i).R.added y) * OrbitalLift.value ((D.series ↑i).Q.P.measure y)
      ((Y.sub i).P.tensor g (D.t i)) := by
  have he : (∑ x, D.ind ↑i ⊤ y x * OrbitalLift.value ((D.series ⊤).P.P.measure x) f) =
      ∑ b, D.ind ↑i ↑i y b * OrbitalLift.value ((D.series ↑i).P.P.measure b) g := by
    simp only [D.transitive, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.mul_sum, D.term i f g hg b]
  have hw := ((D.series ↑i).R.compatible (D.series ↑i).z (D.t i) (Y.r i)
    (D.nonzero i) y _ _ ((D.series ↑i).R.factors y)).2
  rw [he,D.weighted,D.restrict,mul_right_comm]
  refine (congrArg (· * _) hw).trans ?_
  rw [mul_assoc]
  exact congrArg (_ * ·) ((D.series ↑i).R.tensor (D.series ↑i).z (D.t i) y g)

end OrbitalLevis.OrdinaryIntegrals

namespace CoefficientSystem.Resolved.LeviData

open CoefficientCase OrbitalLevis

variable {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}
    (L : X.LeviData A) [PartialOrder L.L.Index] {Y : L.L.Level S}
    (full : X.IdentityBasis Y.full) (sub : ∀ i, X.IdentityBasis (Y.sub i))
    (s : ∀ i, (Y.sub i).I.Stable → ℂ) (hi : UnipotentInductionStatement.{u,v,w,r})
    {p : A.ζ.Part A.V} (hp : A.ζ.IsUnipotentPart A.V p)

/-- Test data from the interval identities. The same rational series give
the coordinate expansions and the diagonal tensor measures. -/
def integralTests (ha : A ∈ X.cases) (D : OrdinaryIntegrals L.W Y)
    (original : (D.series ⊤).P.FromInvariant A.C)
    (enlarged : ∀ M, (D.series M).Q.FromInvariant (Y.atLevi M).C)
    (hl : UnipotentLabelEquivalenceStatement.{u}) (hu : UnipotentClassStatement.{u})
    (hc : UnipotentCentralProjectionStatement.{u,v,w,r,u})
    (hj : UnipotentIntegralProjectionStatement.{u,v,w,r,u})
    (hint : UnipotentInterpolationStatement.{u,u,u})
    (hm : UnipotentMeasureCoordinatesStatement.{u,v,w,r,u}) :
    (L.identityLevel full sub s hi hp).TestData where
  B := D.raw hint
  P := (D.series ⊤).P.P
  Q := (D.series ⊤).splitLifts
  U (i : L.L.Index) := (D.series ↑i).splitLifts
  original := ((hm (D.series ⊤).P.P (D.series ⊤).P.a p hp).2 A.C).mpr
    ((D.series ⊤).P.projectsAt original (X.elliptic ha) hl hu hc hj)
  full := ((hm (D.series ⊤).Q.P (D.series ⊤).Q.a _
    (L.identityParts full sub hi hp).full_unip).2 Y.full.C).mpr
    ((D.series ⊤).Q.projectsAt (enlarged ⊤) (X.elliptic full.member) hl hu hc hj)
  sub (i : L.L.Index) := ((hm (D.series ↑i).Q.P (D.series ↑i).Q.a _
    ((L.identityParts full sub hi hp).sub_unip i)).2 (Y.sub i).C).mpr
    ((D.series ↑i).Q.projectsAt (enlarged ↑i) (X.elliptic (sub i).member) hl hu hc hj)
  support y := (D.series ⊤).P.P.unip ((D.series ⊤).R.old y)
  induced (i : L.L.Index) y :=
    L.supported_identity hi hp i _ ((D.series ↑i).P.P.unip ((D.series ↑i).R.old y))
  tensor y f := by
    change D.unit ⊤ ⊤ y * (∑ x, D.ind ⊤ ⊤ y x * OrbitalLift.value
      ((D.series ⊤).P.P.measure x) f) = _
    rw [D.diagonal,D.restrict]
    exact (D.series ⊤).R.tensor _ _ _ _
  constantTerm i y := ⟨D.t i,D.nonzero i y,D.induced_tensor i y⟩

end CoefficientSystem.Resolved.LeviData
end Langlands.Stabilization.Geometric
